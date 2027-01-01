// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-363-AC-6 (TC-1032): a checked `Navigate` node lowers to one
//! `filament.op.model.navigate` application naming the relationship's model node
//! and the end's role, over the receiver, with no `deref` and no field
//! projection; IR's v2 reader admits the emitted package.

use super::*;
use filament_semantic_value::checking::CheckMode;

fn multiplicity(lower: u64, upper: u64) -> Value {
    json!({"lower": lower, "upper": upper, "ordered": false, "unique": true})
}

/// A navigation relationship `owner/role` of fixture N: declared by the source
/// type, `source-to-target` unless `direction` says otherwise.
fn relationship(
    id: &str,
    direction: &str,
    source: (&str, &str, Value),
    target: (&str, Option<&str>, Value),
) -> Value {
    let mut target_end = json!({
        "type": format!("ix://acme/orders/{}", target.0),
        "multiplicity": target.2,
    });
    if let Some(role) = target.1 {
        target_end["role"] = json!(role);
    }
    json!({
        "identity": format!("ix://acme/orders/relationship/{id}"),
        "category": "structural",
        "composite": false,
        "direction": direction,
        "origin": {"source": {
            "sourceIdentity": "ix://acme/orders/spec",
            "path": "spec.fspec",
            "startLine": 1,
            "startColumn": 1,
        }},
        "sourceEnd": {
            "type": format!("ix://acme/orders/{}", source.0),
            "role": source.1,
            "multiplicity": source.2,
        },
        "targetEnd": target_end,
    })
}

/// The `acme/orders` document with the object types `Fulfilment`, `Order` and
/// `Line` and fixture N's relationships `Fulfilment/order` and `Order/lines`.
fn navigation_document() -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(SPINE_MODEL_DOCUMENT).unwrap();
    let template = document["types"][0].clone();
    let object_type = |name: &str, relationships: Vec<Value>| {
        let mut declared = template.clone();
        declared["identity"] = json!(format!("ix://acme/orders/{name}"));
        declared["displayName"] = json!(name);
        declared["supertypes"] = json!([]);
        declared["fields"] = json!([]);
        declared["operations"] = json!([]);
        declared["relationships"] = json!(relationships);
        declared
    };
    document["types"] = json!([
        object_type(
            "Fulfilment",
            vec![relationship(
                "Fulfilment-order-Order",
                "source-to-target",
                (
                    "Fulfilment",
                    "order",
                    json!({"lower": 0, "ordered": false, "unique": true})
                ),
                ("Order", None, multiplicity(0, 1)),
            )]
        ),
        object_type(
            "Order",
            vec![relationship(
                "Order-lines-Line",
                "bidirectional",
                ("Order", "lines", multiplicity(1, 1)),
                ("Line", Some("owner"), multiplicity(0, 3)),
            )]
        ),
        object_type("Line", vec![]),
    ]);
    crate::emit::tests::wire_bytes(&document).unwrap()
}

const FUNCTIONS: &str = "\
function f1 using v(r: Reference<M::Fulfilment>): Option<Reference<M::Order>> pure { r.order }
function f2 using v(o: Reference<M::Order>): Set<Reference<M::Line>>[0, 3] pure { o.lines }
function f3 using v(l: Reference<M::Line>): Reference<M::Order> pure { l.owner }
";

/// The applications of `identity` in `wire`.
fn applications<'w>(wire: &'w Value, identity: &str) -> Vec<&'w Value> {
    nodes(wire)
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == identity)
        .collect()
}

#[trace("FR-094-AC-4", "FR-093-AC-8")]
#[test]
fn a_field_projection_keeps_both_equal_ordered_set_bounds() {
    let mut document: Value = serde_json::from_slice(SPINE_MODEL_DOCUMENT).unwrap();
    let widget = document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["displayName"] == "Widget")
        .expect("the fixture has a Widget declaration");
    widget["fields"].as_array_mut().unwrap().push(json!({
        "defaultKind": "none",
        "identity": "ix://acme/orders/Widget/flags",
        "multiplicity": {"lower": 2, "upper": 2, "ordered": true, "unique": true},
        "name": "flags",
        "nullable": false,
        "origin": {"generated": {
            "generatorIdentity": "ix://acme/orders/spec",
            "generatorVersion": "1.0.0",
            "inputIdentities": ["ix://acme/orders/Widget"]
        }},
        "presence": "required",
        "typeRef": "ix://filament/native/Boolean"
    }));
    let document = wire_bytes(&document).expect("the domain document encodes");
    let packages = model_input([document.as_slice()]).expect("the domain document reads");
    let unit = b"language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        model M = \"acme/orders\";\n\
        predicate inspect using v(input: M::Widget): Boolean {\n\
            exists(flag in deref(input).flags: flag != false)\n\
        }";
    let graph = assemble_with_models(unit, &packages)
        .expect("the source assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("the projection checks");
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    assert!(emission.omitted().is_empty());
    let emitted_wire = wire(&emission);
    let projections = applications(&emitted_wire, "filament.op.record.project");
    let [projection] = projections.as_slice() else {
        panic!("one projected field, got {projections:?}");
    };
    let result_type = &projection["body"]["result_type"];
    let path: Vec<_> = result_type["path"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect();
    assert_eq!(
        path,
        [
            "bounded_domain",
            "collection_bounds",
            "min",
            "2",
            "max",
            "2"
        ]
    );

    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(&document), document)
        .expect("the selected domain document is retained");
    let read = read_with(&emission, &evidence);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
}

#[trace("FSpec-FR-322-AC-34", "FSpec-FR-322-AC-112", "FSpec-FR-322-AC-288")]
#[test]
fn native_and_authored_exact_float_collections_admit_mixed_equality_in_both_orders() {
    for (width, family) in [("Float32", "float32"), ("Float64", "float64")] {
        let mut document: Value = serde_json::from_slice(SPINE_MODEL_DOCUMENT).unwrap();
        let widget = document["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|ty| ty["displayName"] == "Widget")
            .expect("the fixture has a Widget declaration");
        widget["fields"].as_array_mut().unwrap().push(json!({
            "defaultKind": "none",
            "identity": "ix://acme/orders/Widget/readings",
            "multiplicity": {"lower": 0, "upper": 2, "ordered": true, "unique": false},
            "name": "readings",
            "nullable": false,
            "origin": {"generated": {
                "generatorIdentity": "ix://acme/orders/spec",
                "generatorVersion": "1.0.0",
                "inputIdentities": ["ix://acme/orders/Widget"]
            }},
            "presence": "required",
            "typeRef": format!("ix://filament/native/{width}")
        }));
        let document = wire_bytes(&document).expect("the domain document encodes");
        let packages = model_input([document.as_slice()]).expect("the domain document reads");
        let unit = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             model M = \"acme/orders\";\n\
             predicate member_left using v(a: M::Widget, b: Sequence<{width}[exact]>[0,2]): Boolean {{ deref(a).readings = b }}\n\
             predicate member_right using v(a: Sequence<{width}[exact]>[0,2], b: M::Widget): Boolean {{ a = deref(b).readings }}\n\
             function rounded using v(a: Sequence<{width}[nearest-even]>[0,2], b: Sequence<{width}[nearest-even]>[0,2]): Boolean pure {{ a = b }}"
        );
        let graph = assemble_with_models(unit.as_bytes(), &packages)
            .expect("the source assembles")
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("the mixed and rounded equalities check");
        let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
        assert!(emission.omitted().is_empty());
        let mut evidence = read_evidence(&emission);
        evidence
            .insert_domain_package_document(package_identity(&document), document)
            .expect("the selected domain document is retained");
        let read = read_with(&emission, &evidence);
        let Read::Verified { admitted, .. } = read else {
            panic!("strict read of {width} mixed equality refused: {read:?}");
        };
        let emitted = wire(&emission);
        check_native_float_equality_wire(&emitted, family);
        let mut read_back = emitted;
        read_back["semantic_graph"] =
            serde_json::to_value(admitted.resolved_graph()).expect("admitted semantic graph");
        read_back["checked_term_data"] =
            serde_json::to_value(admitted.checked_term_data()).expect("admitted equality evidence");
        check_native_float_equality_wire(&read_back, family);
    }
}

fn check_native_float_equality_wire(wire: &Value, family: &str) {
    let find_node = |id: &Value| {
        nodes(wire)
            .iter()
            .find(|node| &node["node_id"] == id)
            .expect("referenced node")
    };
    let element = |type_id: &Value| {
        let bounded = find_node(type_id);
        assert_eq!(bounded["semantic_form"], "collection_bounds");
        assert_eq!(bounded["body"]["members"][0]["value"]["value"], "0");
        assert_eq!(bounded["body"]["members"][1]["value"]["value"], "2");
        let sequence = find_node(&bounded["semantic_type"]);
        assert_eq!(sequence["semantic_form"], "sequence");
        find_node(&sequence["body"]["members"][0]["target"])
    };
    let decisions = wire["checked_term_data"]["equality_decisions"]
        .as_array()
        .expect("Plan equality records");
    assert_eq!(decisions.len(), 3);
    let mut mixed = [false; 2];
    let mut rounded = false;
    for decision in decisions {
        assert_eq!(decision["schedule"], "plan");
        let equality = find_node(&decision["application"]);
        assert_eq!(
            equality["body"]["operation"]["identity"],
            "filament.op.structural.eq"
        );
        let source_type = &decision["left"]["source_type"];
        assert_eq!(decision["right"]["source_type"], *source_type);
        let is_projection = |ordinal: usize| {
            let operand = find_node(&equality["body"]["arguments"][ordinal]["target"]);
            assert_eq!(operand["semantic_type"], *source_type);
            let projection =
                operand["body"]["operation"]["identity"] == "filament.op.record.project";
            if projection {
                assert_eq!(operand["body"]["result_type"], *source_type);
            }
            projection
        };
        let element = element(source_type);
        let left_is_member = is_projection(0);
        match (left_is_member, is_projection(1)) {
            (true, false) | (false, true) => {
                let position = usize::from(!left_is_member);
                assert!(!mixed[position], "each operand order occurs once");
                mixed[position] = true;
                assert_eq!(element["node_tag"], "scalar_type");
                assert_eq!(element["semantic_form"], family);
            }
            (false, false) => {
                assert!(!rounded, "one rounded comparison");
                rounded = true;
                assert_eq!(element["semantic_form"], "float_rounding");
                assert_eq!(
                    element["body"]["members"][0]["value"]["value"],
                    "nearest-even"
                );
                assert_eq!(
                    find_node(&element["semantic_type"])["semantic_form"],
                    family
                );
            }
            (true, true) => panic!("the fixture compares one selected and one authored operand"),
        }
    }
    assert_eq!(mixed, [true, true]);
    assert!(rounded);
}

/// FR-363-AC-6, TC-1032: `f1`, `f2` and `f3` each lower to one `query`
/// application of `filament.op.model.navigate` with no laws, mode or leaves, a
/// `relationship_end` member naming the relationship's model node and the
/// near end's role, and the one reference argument; the `result_type` is the
/// function's declared result type; no `deref` or `record.project` node is
/// emitted; and IR's v2 reader admits the package.
#[trace("TC-1032", "FR-363-AC-6")]
#[test]
fn a_navigation_lowers_to_one_navigate_application_over_the_reference() {
    let document = navigation_document();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = \"acme/orders\";\n\
         {FUNCTIONS}"
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("the three navigations check");
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);

    let navigations = applications(&wire, "filament.op.model.navigate");
    assert_eq!(navigations.len(), 3, "one application per navigation");
    assert_eq!(
        applications(&wire, "filament.op.model.deref"),
        Vec::<&Value>::new()
    );
    assert_eq!(
        applications(&wire, "filament.op.record.project"),
        Vec::<&Value>::new()
    );

    let relation = |owner: &str| {
        let found: Vec<&Value> = nodes(&wire)
            .iter()
            .filter(|node| {
                node["node_tag"] == "relation"
                    && node["owner"]["node"] == format!("ix://acme/orders/relationship/{owner}")
            })
            .collect();
        let [relation] = found.as_slice() else {
            panic!("one relation node for {owner}");
        };
        relation["node_id"].clone()
    };
    let result_form = |navigation: &Value| {
        let wanted = &navigation["body"]["result_type"];
        nodes(&wire)
            .iter()
            .find(|node| &node["node_id"] == wanted)
            .map(|node| node["semantic_form"].clone())
            .expect("the result type is a node of the package")
    };
    let expected = [
        ("order", "Fulfilment-order-Order", "option"),
        ("lines", "Order-lines-Line", "collection_bounds"),
        ("owner", "Order-lines-Line", "reference"),
    ];
    for (role, owner, form) in expected {
        let found: Vec<&&Value> = navigations
            .iter()
            .filter(|node| node["body"]["operation"]["member"]["name"] == role)
            .collect();
        let [navigation] = found.as_slice() else {
            panic!("one navigation of {role}");
        };
        let body = &navigation["body"];
        let operation = &body["operation"];
        assert_eq!(body["operator"], "query", "{role}");
        assert_eq!(operation["laws"], json!([]), "{role}");
        assert_eq!(operation["leaves"], json!([]), "{role}");
        assert_eq!(operation["mode"], Value::Null, "{role}");
        assert_eq!(operation["member"]["kind"], "relationship_end", "{role}");
        assert_eq!(
            operation["member"]["declaration"],
            relation(owner),
            "{role}: the relationship's model node"
        );
        let arguments = body["arguments"].as_array().unwrap();
        assert_eq!(arguments.len(), 1, "{role}: the receiver only");
        assert_eq!(arguments[0]["term"], "reference", "{role}");
        assert_eq!(result_form(navigation), form, "{role}: result_type");
    }

    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(&document[..]), &document[..])
        .expect("a fresh evidence key");
    assert!(
        matches!(read_with(&emission, &evidence), Read::Verified { .. }),
        "IR's v2 reader admits the package"
    );
}
