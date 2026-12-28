// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-1398 acceptance evidence. No current FSL spec criterion covers
//! selected model tuple witness row production.

use super::*;
use filament_semantic_value::checking::CheckMode;
use fsl_semantics::model::intake::meaning;

use super::tc235_k2 as fixture;

fn tuple_document(include_tuple: bool) -> Vec<u8> {
    if !include_tuple {
        return crate::emit::tests::wire_bytes(&fixture::k2())
            .expect("the package without the tuple serializes");
    }
    let tuple = fixture::declaration(
        "Pair",
        "tuple",
        json!({
            "positions": [
                {
                    "identity": fixture::id("Pair/p0"),
                    "typeRef": "ix://filament/native/Boolean",
                    "origin": fixture::origin("Pair/p0"),
                },
                {
                    "identity": fixture::id("Pair/p1"),
                    "typeRef": "ix://filament/native/Boolean",
                    "origin": fixture::origin("Pair/p1"),
                },
            ],
        }),
    );
    let tuple_construct = json!({
        "kind": {"module": fixture::BUSINESS, "name": "tuple"},
        "moduleVersion": "1.0.0",
        "construct": {
            "identity": "none",
            "shape": "tuple",
            "members": {"positions": "required"},
            "meaning": meaning::TUPLE_VALUE_TYPE,
        },
    });
    crate::emit::tests::wire_bytes(&fixture::domain_document(
        vec![tuple],
        vec![tuple_construct],
    ))
    .expect("the tuple model document serializes")
}

fn emit_with_tuple_source(tuple_is_referenced: bool) -> (CheckedPackage, Emission, Vec<u8>) {
    let document = tuple_document(tuple_is_referenced);
    let packages = crate::emit::tests::model_input([document.as_slice()])
        .expect("the tuple package is admitted");
    let function = if tuple_is_referenced {
        "function keep using v(x: M::Pair): M::Pair pure { x }"
    } else {
        "function keep using v(): Boolean pure { true }"
    };
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {:?};\n{function}\n",
        fixture::PACKAGE,
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let checked = CheckedPackage::link(graph);
    let emission = emit_checked(&checked).expect("the package emits");
    (checked, emission, document)
}

fn emit_with_model_tuple_and_union() -> (CheckedPackage, Emission, Vec<u8>) {
    let source_origin = |line: u64| {
        json!({
            "source": {
                "sourceIdentity": fixture::id("model/phase"),
                "path": "model.fspec",
                "startLine": line,
                "startColumn": 1,
            }
        })
    };
    let tuple = fixture::declaration(
        "Slot",
        "tuple",
        json!({
            "positions": [
                {
                    "identity": fixture::id("Slot/p0"),
                    "typeRef": "ix://filament/native/Boolean",
                    "origin": fixture::origin("Slot/p0"),
                },
                {
                    "identity": fixture::id("Slot/p1"),
                    "typeRef": "ix://filament/native/Integer",
                    "origin": fixture::origin("Slot/p1"),
                },
            ],
        }),
    );
    let phase = fixture::declaration(
        "Phase",
        "tier",
        json!({
            "variants": [
                {
                    "identity": fixture::id("variant/Phase-Armed"),
                    "name": "Armed",
                    "origin": source_origin(1),
                    "payloadType": "ix://filament/native/Clock",
                },
                {
                    "identity": fixture::id("variant/Phase-Idle"),
                    "name": "Idle",
                    "origin": source_origin(2),
                },
            ],
        }),
    );
    let tuple_construct = json!({
        "kind": {"module": fixture::BUSINESS, "name": "tuple"},
        "moduleVersion": "1.0.0",
        "construct": {
            "identity": "none",
            "shape": "tuple",
            "members": {"positions": "required"},
            "meaning": meaning::TUPLE_VALUE_TYPE,
        },
    });
    let union_construct = json!({
        "kind": {"module": fixture::BUSINESS, "name": "tier"},
        "moduleVersion": "1.0.0",
        "construct": {
            "identity": "none",
            "shape": "enumeration",
            "members": {"variants": "required"},
            "meaning": meaning::VARIANT_TYPE,
        },
    });
    let document = crate::emit::tests::wire_bytes(&fixture::domain_document(
        vec![tuple, phase],
        vec![tuple_construct, union_construct],
    ))
    .expect("the selected model tuple and union document serializes");
    let packages = crate::emit::tests::model_input([document.as_slice()])
        .expect("the selected model document is admitted");
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {:?};\n\
         function keepSlot using v(x: M::Slot): M::Slot pure {{ x }}\n\
         function keepPhase using v(x: M::Phase): M::Phase pure {{ x }}\n",
        fixture::PACKAGE,
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the tuple and union unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the tuple and union unit checks: {refusals:?}"));
    let checked = CheckedPackage::link(graph);
    let emission = emit_checked(&checked).expect("the package emits both selected types");
    (checked, emission, document)
}

fn emit_with_bounded_rational_tuple_and_union(
    max_denominator: i64,
) -> (CheckedPackage, Emission, Vec<u8>) {
    let ratio = fixture::id("Ratio");
    let constraint = |keyword: &str, value: i64| {
        let identity = format!("{ratio}/constraints/{keyword}");
        json!({
            "identity": identity,
            "keyword": keyword,
            "operands": {"value": value},
            "appliesTo": ratio,
            "diagnosticCode": format!("rational.{keyword}"),
            "origin": {"generated": {
                "generatorIdentity": identity,
                "generatorVersion": "1.0.0",
                "inputIdentities": [identity],
            }},
        })
    };
    let ratio_type = fixture::declaration(
        "Ratio",
        "value_type",
        json!({
            "scalar": "rational",
            "constraints": [
                constraint("maxDenominator", max_denominator),
                constraint("minNumerator", -3),
                constraint("minDenominator", 1),
                constraint("maxNumerator", 7),
            ],
        }),
    );
    let tuple = fixture::declaration(
        "P",
        "tuple",
        json!({"positions": [{
            "identity": fixture::id("P/p0"),
            "typeRef": fixture::id("Ratio"),
            "origin": fixture::origin("P/p0"),
        }]}),
    );
    let variant = fixture::declaration(
        "V",
        "tier",
        json!({"variants": [{
            "identity": fixture::id("variant/V-c"),
            "name": "c",
            "origin": {"source": {
                "sourceIdentity": fixture::id("model/phase"),
                "path": "model.fspec",
                "startLine": 1,
                "startColumn": 1,
            }},
            "payloadType": fixture::id("Ratio"),
        }]}),
    );
    let value_type_construct = json!({
        "kind": {"module": fixture::BUSINESS, "name": "value_type"},
        "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": "record", "members": {},
            "meaning": meaning::VALUE_TYPE},
    });
    let tuple_construct = json!({
        "kind": {"module": fixture::BUSINESS, "name": "tuple"},
        "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": "tuple", "members": {"positions": "required"},
            "meaning": meaning::TUPLE_VALUE_TYPE},
    });
    let union_construct = json!({
        "kind": {"module": fixture::BUSINESS, "name": "tier"},
        "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": "enumeration", "members": {"variants": "required"},
            "meaning": meaning::VARIANT_TYPE},
    });
    let tree = fixture::domain_document(
        vec![ratio_type, tuple, variant],
        vec![value_type_construct, tuple_construct, union_construct],
    );
    let document = crate::emit::tests::wire_bytes(&tree)
        .expect("the bounded Rational tuple and union document serializes");
    // FCD's published scalar vocabulary does not include Rational, while the
    // FSL-neutral intake model still carries exact bounded Rational records.
    // Exercise that admitted neutral representation directly so these tests
    // can keep asserting the emitter's exact rational-range rows.
    let mut packages = fsl_semantics::model::intake::ModelPackageInput::new();
    packages
        .insert(
            fixture::PACKAGE.to_owned(),
            fsl_semantics::model::intake::ModelPackageDocument::from_value(tree),
            u64::try_from(document.len()).expect("document length fits u64"),
        )
        .expect("the selected model identity is unique");
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {:?};\n\
         function keepRatio using v(x: M::Ratio): M::Ratio pure {{ x }}\n\
         function keepTuple using v(x: M::P): M::P pure {{ x }}\n\
         function keepVariant using v(x: M::V): M::V pure {{ x }}\n",
        fixture::PACKAGE,
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the bounded Rational tuple and union unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| {
            panic!("the bounded Rational tuple and union check: {refusals:?}")
        });
    let checked = CheckedPackage::link(graph);
    let emission = emit_checked(&checked).expect("the bounded Rational tuple and union emit");
    (checked, emission, document)
}

/// FR-505-AC-10 (TC-1300): the tuple position and variant payload both carry
/// the literal bounded Rational type and reference the emitted rational-range
/// node from the selected package.
#[trace("FR-505-AC-10", "TC-1300")]
#[test]
fn bounded_rational_tuple_position_and_variant_payload_keep_the_range_node() {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_exact::{Integer, ValueType};

    let (checked, emission, _document) = emit_with_bounded_rational_tuple_and_union(12);
    let semantic = checked.checker_record().semantic_graph();
    let tuple_node = semantic
        .nodes()
        .find(|node| {
            node.semantic_form() == "tuple_value_type"
                && matches!(node.owner(), Some(fsl_semantics::check::Owner::Model(owner))
                    if owner.node() == fixture::id("P"))
        })
        .expect("the selected P tuple is a model node");
    let tuple_type = checked
        .checker_record()
        .scope()
        .types()
        .composite(&tuple_node.key(), &bounds, &storage)
        .expect("an uncancelled lookup")
        .expect("P has an admitted checked tuple type");
    let filament_semantic_value::declaration::CompositeShape::Tuple(positions) = tuple_type.shape()
    else {
        panic!("P is checked as a tuple type")
    };
    assert_eq!(positions.len(), 1);
    assert_eq!(
        positions[0],
        ValueType::Rational(
            {
                let (b, s) = crate::emit::tests::execution();
                filament_exact::RationalDomain::construct(
                    {
                        let (b, s) = crate::emit::tests::execution();
                        filament_exact::IntegerInterval::construct(
                            Integer::from(-3_i64),
                            Integer::from(7_i64),
                            &b,
                            &s,
                        )
                    }
                    .expect("ordered numerator bounds"),
                    {
                        let (b, s) = crate::emit::tests::execution();
                        filament_exact::IntegerInterval::construct(
                            Integer::from(1_i64),
                            Integer::from(12_i64),
                            &b,
                            &s,
                        )
                    }
                    .expect("positive denominator bounds"),
                    &b,
                    &s,
                )
            }
            .expect("valid Rational bounds"),
        ),
        "p0 has exactly Rational[-3, 7; 1, 12]"
    );

    let wire = wire(&emission);
    let range_nodes: Vec<_> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "rational_range")
        .collect();
    assert_eq!(
        range_nodes.len(),
        1,
        "one bounded Rational range node is emitted"
    );
    assert!(
        range_nodes[0]["node_id"]
            == json!({"ordinal": 0, "package": "pkg", "path": [
                "bounded_domain", "rational_range", "numerator_min", {"node": 0}, "-3",
                "numerator_max", "7", "denominator_min", "1", "denominator_max", "12", {"node": 1}
            ]}),
        "the emitted rational_range node has the exact AC-1 bounds identity: {}",
        range_nodes[0]["node_id"]
    );

    let union_rows = emission.selected_model_union_rows();
    assert_eq!(union_rows.len(), 1);
    let [case] = union_rows[0].cases.as_slice() else {
        panic!("V has the one case c")
    };
    assert_eq!(case.name.as_ref(), "c");
    let filament_contract_model::SelectedModelUnionPayload::Data {
        node: payload_node,
        original_type,
    } = &case.payload
    else {
        panic!("c carries Ratio as data")
    };
    assert_eq!(
        original_type.as_ref(),
        &ValueType::Rational(
            {
                let (b, s) = crate::emit::tests::execution();
                filament_exact::RationalDomain::construct(
                    {
                        let (b, s) = crate::emit::tests::execution();
                        filament_exact::IntegerInterval::construct(
                            Integer::from(-3_i64),
                            Integer::from(7_i64),
                            &b,
                            &s,
                        )
                    }
                    .expect("ordered numerator bounds"),
                    {
                        let (b, s) = crate::emit::tests::execution();
                        filament_exact::IntegerInterval::construct(
                            Integer::from(1_i64),
                            Integer::from(12_i64),
                            &b,
                            &s,
                        )
                    }
                    .expect("positive denominator bounds"),
                    &b,
                    &s,
                )
            }
            .expect("valid Rational bounds"),
        ),
        "c's payload has exactly Rational[-3, 7; 1, 12]"
    );
    assert_eq!(
        serde_json::to_value(payload_node).expect("the payload type node id serializes"),
        range_nodes[0]["node_id"],
        "c's payload names the emitted rational_range node"
    );
}

#[trace("FSpec-FR-322-AC-385")]
#[test]
fn repeated_rational_denominator_bounds_keep_both_endpoint_segments() {
    let (_, emission, _) = emit_with_bounded_rational_tuple_and_union(1);
    let wire = wire(&emission);
    let range = nodes(&wire)
        .iter()
        .find(|node| node["semantic_form"] == "rational_range")
        .expect("the bounded Rational range is emitted");
    assert_eq!(
        range["node_id"]["path"],
        json!([
            "bounded_domain", "rational_range", "numerator_min", {"node": 0}, "-3",
            "numerator_max", "7", "denominator_min", "1", "denominator_max", "1", {"node": 1}
        ])
    );
}

/// A selected tuple row names the full structural id of the emitted model
/// tuple; a package without that tuple has no row or node.
#[test]
fn selected_tuple_rows_match_emitted_model_nodes_and_skip_absent_nodes() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (_, emission, _) = emit_with_tuple_source(true);
    let emitted_wire = wire(&emission);
    let tuple_nodes: Vec<&Value> = nodes(&emitted_wire)
        .iter()
        .filter(|node| node["node_tag"] == "model" && node["semantic_form"] == "tuple_value_type")
        .collect();
    let [tuple_node] = tuple_nodes.as_slice() else {
        panic!("one selected model tuple node is emitted")
    };
    let [row] = emission.selected_tuple_declaration_rows() else {
        panic!("one tuple witness accompanies the emitted tuple")
    };
    assert_eq!(row.selected_document.as_ref(), fixture::PACKAGE);
    assert_eq!(row.original_identity.as_ref(), fixture::id("Pair").as_str());
    assert_eq!(
        row.node_key,
        fsl_semantics::model::key::model_node_key(
            fixture::PACKAGE,
            "model",
            "tuple_value_type",
            &fixture::id("Pair"),
            &bounds,
            &storage
        )
        .expect("the selected model tuple key is valid")
    );
    assert_eq!(
        serde_json::to_value(&row.structural_node).expect("the row id serializes"),
        tuple_node["node_id"]
    );

    let (_, absent, _) = emit_with_tuple_source(false);
    assert!(
        absent.selected_tuple_declaration_rows().is_empty(),
        "a row is omitted when its selected tuple node is not emitted"
    );
    assert!(!nodes(&wire(&absent)).iter().any(|node| {
        node["node_tag"] == "model" && node["semantic_form"] == "tuple_value_type"
    }));
}

/// FR-352/FR-354: FSL's model-intake rows join the admitted runtime type view;
/// IR refuses the same tuple when its producer witness is omitted.
#[test]
fn selected_tuple_row_projects_the_admitted_type_and_missing_row_refuses() {
    let (bounds, storage) = crate::emit::tests::execution();
    use crate::read::read_checked_package_v2;
    use crate::V2ReadLimits;
    use filament_contract_model::ExactTypeProjectionErrorCode;

    let (checked, emission, document) = emit_with_tuple_source(true);
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(package_identity(&document), document.clone())
        .expect("the selected model document is evidence for admission");
    let read = read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .expect("IR admits the producer rows' package");
    let admitted = read.into_value().admitted;
    let identities = checked
        .selected_rows()
        .exact_identities(&admitted, &bounds, &storage)
        .expect("the selected declaration and field rows join admission");

    let projected = admitted
        .project_selected_type_declarations_bounded(
            &identities,
            emission.selected_tuple_declaration_rows(),
            emission.selected_source_unit_rows(),
            &bounds,
            &storage,
        )
        .expect("the complete selected model type view joins");
    let [tuple] = projected.tuples() else {
        panic!("the selected tuple is projected exactly once");
    };
    assert_eq!(tuple.original_identity(), fixture::id("Pair"));
    assert_eq!(
        tuple.node_key(),
        &emission.selected_tuple_declaration_rows()[0].node_key
    );
    let refusal = admitted
        .project_selected_type_declarations_bounded(
            &identities,
            &[],
            emission.selected_source_unit_rows(),
            &bounds,
            &storage,
        )
        .expect_err("a missing selected tuple row refuses the complete projection");
    assert!(matches!(
        refusal,
        filament_contract_model::SelectedTypeDeclarationsBoundedError::Refused(refusal)
            if refusal.code == ExactTypeProjectionErrorCode::UnavailableIdentityWitness
    ));
}

/// FR-531-AC-51 (TC-1331): identities/8 carries and joins both selected model
/// tuple and union witnesses, and the runtime projection preserves the tuple
/// position types and union case identities.
#[trace("FR-531-AC-51", "TC-1331")]
#[test]
fn model_tuple_and_union_rows_round_trip_and_project_their_exact_identities() {
    let (bounds, storage) = crate::emit::tests::execution();
    use crate::{IdentityFileRefusal, ReadIdentityRows};

    let (_, emission, document) = emit_with_model_tuple_and_union();
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(package_identity(&document), document.clone())
        .expect("the selected model document is evidence for admission");
    let read_package = crate::read::read_checked_package_v2(
        emission.package().bytes(),
        library(),
        crate::V2ReadLimits::fixture(),
        &evidence,
    )
    .expect("the emitted package admits");
    let admitted = read_package.into_value().admitted;
    let rows = crate::emit::identity_rows::identity_rows(&emission, &admitted, &bounds, &storage)
        .expect("the writer includes complete selected-model witnesses");
    let bytes = rows
        .to_bytes(&admitted, &bounds, &storage)
        .expect("identities/8 writes");
    let value: Value = serde_json::from_slice(&bytes).expect("the identity file is JSON");
    assert_eq!(value["format"], crate::IDENTITIES_FORMAT);
    assert_eq!(value["model_tuples"].as_array().unwrap().len(), 1);
    assert_eq!(value["model_unions"].as_array().unwrap().len(), 1);
    assert_eq!(
        rows.to_bytes(&admitted, &bounds, &storage)
            .expect("the same rows write again"),
        bytes,
        "two writes of equal input are byte-identical"
    );

    let read = ReadIdentityRows::read(&bytes, &admitted, &bounds, &storage)
        .expect("tuple and union rows join against the admitted package");
    assert_eq!(
        read.model_tuples(),
        emission.selected_tuple_declaration_rows()
    );
    assert_eq!(read.model_unions(), emission.selected_model_union_rows());
    assert_eq!(
        read.to_bytes(&admitted, &bounds, &storage)
            .expect("the read rows write"),
        bytes
    );
    let identities = read
        .selected(&admitted, &bounds, &storage)
        .expect("the complete identity rows project");
    let projected = admitted
        .project_selected_type_declarations_bounded(
            &identities,
            read.model_tuples(),
            emission.selected_source_unit_rows(),
            &bounds,
            &storage,
        )
        .expect("the selected tuple and union types project");
    let [slot] = projected.tuples() else {
        panic!("Slot is projected exactly once")
    };
    assert_eq!(slot.original_identity(), "ix://test/orders/Slot");
    assert_eq!(slot.positions().len(), 2);
    assert_eq!(slot.positions()[0], filament_exact::ValueType::Boolean);
    assert_eq!(slot.positions()[1], filament_exact::ValueType::Integer);
    assert_eq!(read.model_unions()[0].cases[0].name.as_ref(), "Armed");
    assert_eq!(read.model_unions()[0].cases[1].name.as_ref(), "Idle");
    assert_eq!(projected.unions(), read.model_unions());

    let mut missing_tuples = value.clone();
    missing_tuples
        .as_object_mut()
        .unwrap()
        .remove("model_tuples");
    assert!(matches!(
        ReadIdentityRows::read(
            &serde_json::to_vec(&missing_tuples).unwrap(),
            &admitted,
            &bounds,
            &storage
        ),
        Err(IdentityFileRefusal::Malformed {
            member: crate::IdentityMember::ModelTuples
        })
    ));
    let mut missing_unions = value.clone();
    missing_unions
        .as_object_mut()
        .unwrap()
        .remove("model_unions");
    assert!(matches!(
        ReadIdentityRows::read(
            &serde_json::to_vec(&missing_unions).unwrap(),
            &admitted,
            &bounds,
            &storage
        ),
        Err(IdentityFileRefusal::Malformed {
            member: crate::IdentityMember::ModelUnions
        })
    ));

    let mut malformed_tuple = value.clone();
    malformed_tuple["model_tuples"][0]["unknown"] = json!(true);
    assert!(matches!(
        ReadIdentityRows::read(
            &serde_json::to_vec(&malformed_tuple).unwrap(),
            &admitted,
            &bounds,
            &storage
        ),
        Err(IdentityFileRefusal::Malformed {
            member: crate::IdentityMember::ModelTuples
        })
    ));
    let mut foreign_tuple = value;
    foreign_tuple["model_tuples"][0]["selected_document"] = json!("foreign/document");
    assert!(matches!(
        ReadIdentityRows::read(
            &serde_json::to_vec(&foreign_tuple).unwrap(),
            &admitted,
            &bounds,
            &storage
        ),
        Err(IdentityFileRefusal::Native(_))
    ));
}

/// The type-form table over the emitted bounded Rational node: the one range
/// reader the source route and the hybrid route share reads the emitted node
/// as `Rational[-3, 7; 1, 12]`, and a node whose bound members are not the
/// reader's refuses as `Unsupported`, which the hybrid route reports as its
/// shape fault.
#[test]
fn the_shared_range_reader_reads_the_emitted_rational_range_and_refuses_a_forged_one() {
    let (bounds, storage) = crate::emit::tests::execution();
    use crate::reader_protocol_projection::{rational_range_type, TypeError};
    use filament_exact::{Integer, ValueType};

    let (_checked, emission, _document) = emit_with_bounded_rational_tuple_and_union(12);
    let wire = wire(&emission);
    let range = nodes(&wire)
        .iter()
        .find(|node| node["semantic_form"] == "rational_range")
        .expect("the bounded Rational range node is emitted");
    let node: filament_contract_model::CheckedSemanticNodeV2 =
        serde_json::from_value(range.clone()).expect("the emitted node reads back");
    let expected = ValueType::Rational(
        {
            let (b, s) = crate::emit::tests::execution();
            filament_exact::RationalDomain::construct(
                {
                    let (b, s) = crate::emit::tests::execution();
                    filament_exact::IntegerInterval::construct(
                        Integer::from(-3_i64),
                        Integer::from(7_i64),
                        &b,
                        &s,
                    )
                }
                .unwrap(),
                {
                    let (b, s) = crate::emit::tests::execution();
                    filament_exact::IntegerInterval::construct(
                        Integer::from(1_i64),
                        Integer::from(12_i64),
                        &b,
                        &s,
                    )
                }
                .unwrap(),
                &b,
                &s,
            )
        }
        .unwrap(),
    );
    assert!(matches!(rational_range_type(&node, &bounds, &storage), Ok(read) if read == expected));
    let forged: filament_contract_model::CheckedSemanticNodeV2 = serde_json::from_str(
        &serde_json::to_string(range)
            .unwrap()
            .replace("numerator_min", "numerator_least"),
    )
    .expect("the forged node still reads as a node");
    assert!(matches!(
        rational_range_type(&forged, &bounds, &storage),
        Err(TypeError::Unsupported)
    ));
}

/// The emitter's built-in scalar nodes, read from the emitted package: each
/// is `["scalar_type", form]` at ordinal 0 under the checked package, the
/// form's one path (`node_path::builtin_scalar_names`) and a hand-written one.
#[test]
fn the_emitted_builtin_scalar_nodes_have_the_scalar_type_form_path() {
    use fsl_semantics::check::{node_path::builtin_scalar_names, BuiltinScalar};

    let (_checked, emission, _document) = emit_with_bounded_rational_tuple_and_union(12);
    let wire = wire(&emission);
    let mut seen = 0;
    for (scalar, form) in [
        (BuiltinScalar::Boolean, "boolean"),
        (BuiltinScalar::Integer, "integer"),
        (BuiltinScalar::Rational, "rational"),
    ] {
        let Some(node) = nodes(&wire)
            .iter()
            .find(|node| node["node_tag"] == "scalar_type" && node["semantic_form"] == form)
        else {
            continue;
        };
        seen += 1;
        assert_eq!(node["node_id"]["path"], json!(["scalar_type", form]));
        assert_eq!(node["node_id"]["ordinal"], json!(0));
        assert_eq!(builtin_scalar_names(scalar), ["scalar_type", form]);
    }
    assert!(seen > 0, "the package emits at least one built-in scalar");
}
