// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-710-AC-21: lower one outer collection wrapper to a field's element type
//! and multiplicity, retaining required/optional presence independently.

use crate::bounded::{compile_model_unit, compile_model_unit_with_causes, package_input};
use crate::kernel::read_domain_package;
use filament_exact::Presence;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::{DomainPackageRecord, NativeValueType, ValueTypeRef};
use fsl_semantics::model::intake::admit;
use ix_trace_rs::trace;

const COLLECTION_FIELDS: &str = r#"language "ix:native" edition "1-draft";
domain "example/collections";
object Ring {
  slots: Sequence<Option<Boolean>>[2,2];
  members: Set<Boolean>[3,4];
  entries: Bag<Boolean>[1,5];
  orderedMembers: OrderedSet<Boolean>[0,6];
  optionalMembers: Set<Boolean>[0,2]?;
  unboundedMembers: Bag<Boolean>;
  singleton: Sequence<Boolean>[1,1];
}
"#;

#[trace("FR-710-AC-21", "FR-710-AC-23", "TC-1942")]
#[test]
fn outer_collection_wrappers_lower_to_field_multiplicity_and_element_type() {
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_forms::cst::parse(
        &context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:collections"),
        "collections.fsl",
        COLLECTION_FIELDS.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("collection field model parses");
    let first = compile_model_unit(&parsed, ModelNormalizationLimits::default())
        .expect("collection field model compiles");
    let second = compile_model_unit(&parsed, ModelNormalizationLimits::default())
        .expect("the same collection model compiles again");
    assert_eq!(
        first.bytes(),
        second.bytes(),
        "model bytes are deterministic"
    );

    let packages = package_input([first.bytes()]).expect("compiled document is package input");
    let (selection, document) = admit(
        "example/collections",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits the compiled model");
    let domain = read_domain_package(selection, &document).expect("admitted records are readable");

    let fields = domain
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::FieldMember(field) => Some((field.key.node.as_str(), field)),
            _ => None,
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    let expected = [
        ("slots", 2, Some(2), true, false, true),
        ("members", 3, Some(4), false, true, true),
        ("entries", 1, Some(5), false, false, true),
        ("orderedMembers", 0, Some(6), true, true, true),
        ("optionalMembers", 0, Some(2), false, true, false),
        ("unboundedMembers", 0, None, false, false, true),
        ("singleton", 1, Some(1), true, false, true),
    ];

    for (name, lower, upper, ordered, unique, required) in expected {
        let field = fields
            .get(format!("ix://example/collections/Ring/{name}").as_str())
            .unwrap_or_else(|| panic!("missing field {name}"));
        assert_eq!(field.multiplicity.lower, lower, "{name}");
        assert_eq!(field.multiplicity.upper, upper, "{name}");
        assert_eq!(field.multiplicity.ordered, ordered, "{name}");
        assert_eq!(field.multiplicity.unique, unique, "{name}");
        assert_eq!(
            field.presence,
            if required {
                Presence::Required
            } else {
                Presence::Optional
            },
            "{name}"
        );
        let field_origin = &domain
            .original(&field.key)
            .expect("field origin is retained")
            .origin;
        assert_eq!(
            field_origin["source"]["sourceIdentity"], "ix://agent-ix/test:collections",
            "{name}"
        );
        assert_eq!(field_origin["source"]["path"], "collections.fsl", "{name}");
    }
    for name in [
        "members",
        "entries",
        "orderedMembers",
        "optionalMembers",
        "unboundedMembers",
        "singleton",
    ] {
        assert_eq!(
            fields[format!("ix://example/collections/Ring/{name}").as_str()].value_type,
            ValueTypeRef::Native(NativeValueType::Boolean),
            "{name} retains the element type directly"
        );
    }

    let slots = fields["ix://example/collections/Ring/slots"];
    let option_key = match &slots.value_type {
        ValueTypeRef::Package(key) => key,
        other => panic!("slots must reference the generated Option type, got {other:?}"),
    };
    assert_eq!(
        option_key.node,
        "ix://example/collections/Option_Ring_slots"
    );
    assert!(
        domain.records.iter().any(|record| matches!(
            record,
            DomainPackageRecord::OptionType(option)
                if option.key == *option_key
                    && option.inner == ValueTypeRef::Native(NativeValueType::Boolean)
        )),
        "Option.inner resolves to native Boolean"
    );
    assert!(
        domain.records.iter().all(|record| !matches!(
            record,
            DomainPackageRecord::SequenceType(sequence)
                if sequence.key.node == "ix://example/collections/Sequence_Ring_slots"
        )),
        "the field's outer wrapper is its multiplicity, not a Sequence node"
    );

    let wire: serde_json::Value = serde_json::from_slice(first.bytes()).unwrap();
    let option = wire["types"]
        .as_array()
        .unwrap()
        .iter()
        .find(|value| value["identity"] == option_key.node)
        .expect("generated Option node is present");
    assert_eq!(
        option["origin"]["source"]["sourceIdentity"],
        "ix://agent-ix/test:collections"
    );
    assert_eq!(option["origin"]["source"]["path"], "collections.fsl");
    assert_eq!(option["origin"]["source"]["startLine"], 4);
    assert_eq!(option["inner"], "ix://filament/native/Boolean");
}

#[trace("FR-710-AC-22", "FR-710-AC-24", "TC-1942")]
#[test]
fn a_separate_field_multiplicity_on_a_collection_field_is_refused() {
    let context = fsl_cst::ParserContext::new();
    for (domain, field) in [
        (
            "example/dual-bounds",
            "items: Sequence<Boolean>[2,2]? [0,3];",
        ),
        (
            "example/implicit-bounds",
            "items: Sequence<Boolean>? [0,3];",
        ),
    ] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\ndomain \"{domain}\";\nobject O {{ {field} }}\n"
        );
        let parsed = fsl_forms::cst::parse(
            &context,
            fsl_foundation::SourceIdentity::new("agent-ix", format!("test:{domain}")),
            "dual-bounds.fsl",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("the grammar admits the independent suffixes");
        let diagnostics =
            compile_model_unit_with_causes(&parsed, ModelNormalizationLimits::default())
                .expect_err("one FR-154 multiplicity cannot preserve both meanings");
        assert_eq!(diagnostics.len(), 1);
        let diagnostic = &diagnostics[0];
        assert_eq!(diagnostic.code, fsl_foundation::Code::InvalidModelBinding);
        assert_eq!(diagnostic.cause().as_str(), "unpreserved-model-meaning");
        let span = diagnostic
            .byte_span()
            .expect("refusal has an exact source span");
        assert_eq!(&source.as_bytes()[span.start..span.end], b"[");
        assert!(diagnostic
            .message
            .contains("one admitted field multiplicity"));
    }
}

#[trace("FR-710-AC-24", "TC-1942")]
#[test]
fn bounded_integer_elements_and_option_operation_results_are_admitted() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/w01";
record OperationOptionResult_4_Ring_7_dequeue { value_field: Boolean; }
object Ring {
  slots: Sequence<Int[0,9]>[2,2];
  dequeue_result: Option<Boolean>;
  operation dequeue(): Option<Boolean>;
}
"#;
    let parsed = fsl_forms::cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "test:w01-option-result"),
        "ring.fsl",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("W01-shaped model parses");
    let compiled = compile_model_unit(&parsed, ModelNormalizationLimits::default())
        .expect("bounded collection element and Option result compile");
    let packages = package_input([compiled.bytes()]).expect("document is package input");
    let (selection, document) = admit(
        "example/w01",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits collection element and Option result");
    let domain = read_domain_package(selection, &document).expect("admitted records are readable");

    let wire: serde_json::Value = serde_json::from_slice(compiled.bytes()).unwrap();
    let types = wire["types"].as_array().unwrap();
    let expected_option_identity = "ix://example/w01/operation-option-result-4-Ring-7-dequeue";
    let option = types
        .iter()
        .find(|node| node["identity"] == expected_option_identity)
        .expect("operation result Option has exact display name");
    let option_identity = option["identity"].as_str().unwrap();
    assert_eq!(
        option_identity,
        "ix://example/w01/operation-option-result-4-Ring-7-dequeue"
    );
    assert_eq!(option["inner"], "ix://filament/native/Boolean");
    assert_eq!(option["displayName"], "Option<Boolean>");
    assert!(
        types.iter().any(|node| {
            node["identity"] == "ix://example/w01/Option_Ring_dequeue_result"
                && node["kind"] == "option"
        }),
        "field Option identity remains separate from the operation result"
    );
    assert!(
        types.iter().any(|node| {
            node["identity"] == "ix://example/w01/OperationOptionResult_4_Ring_7_dequeue"
                && node["kind"]["name"] == "record_value_type"
        }),
        "the formerly colliding authored record retains its identity"
    );
    assert!(
        domain.records.iter().any(|record| matches!(
            record,
            DomainPackageRecord::RecordValueType(found)
                if found.key.node == "ix://example/w01/OperationOptionResult_4_Ring_7_dequeue"
        )),
        "FR-154 retains the authored record under its own key"
    );
    assert!(domain.records.iter().any(|record| matches!(
        record,
        DomainPackageRecord::OptionType(found)
            if found.key.node == option["identity"].as_str().unwrap()
                && found.inner == ValueTypeRef::Native(NativeValueType::Boolean)
    )));
    let ring = types
        .iter()
        .find(|node| node["identity"] == "ix://example/w01/Ring")
        .expect("Ring object is emitted");
    let dequeue = ring["operations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|operation| operation["name"] == "dequeue")
        .expect("dequeue operation is emitted");
    assert_eq!(dequeue["returns"]["typeRef"], option_identity);
    assert!(
        domain.records.iter().any(|record| matches!(
            record,
            DomainPackageRecord::OperationMember(operation)
                if operation.key.node == "ix://example/w01/Ring/dequeue"
                    && matches!(operation.result.as_ref().map(|result| &result.value_type),
                        Some(ValueTypeRef::Package(key)) if key.node == option_identity)
        )),
        "the admitted operation result resolves to the same Option node"
    );
    let bounded = types
        .iter()
        .find(|node| {
            node["kind"]["name"] == "value_type"
                && node["scalar"] == "integer"
                && node["constraints"].as_array().is_some_and(|constraints| {
                    constraints.iter().any(|constraint| {
                        constraint["keyword"] == "min" && constraint["operands"]["value"] == "0"
                    }) && constraints.iter().any(|constraint| {
                        constraint["keyword"] == "max" && constraint["operands"]["value"] == "9"
                    })
                })
        })
        .expect("bounded integer element emits its scalar alias and exact constraints");
    let bounded_identity = bounded["identity"].as_str().unwrap();
    assert_eq!(
        bounded["origin"]["source"]["sourceIdentity"],
        "ix://agent-ix/test:w01-option-result"
    );
    let inline_int_start = source.find("Int[0,9]").unwrap();
    let inline_int_line = source[..inline_int_start]
        .bytes()
        .filter(|byte| *byte == b'\n')
        .count()
        + 1;
    assert_eq!(bounded["origin"]["source"]["startLine"], inline_int_line);
    assert!(domain.records.iter().any(|record| matches!(
        record,
        DomainPackageRecord::FieldMember(field)
            if field.key.node == "ix://example/w01/Ring/slots"
                && field.multiplicity.lower == 2
                && field.multiplicity.upper == Some(2)
                && matches!(&field.value_type, ValueTypeRef::Package(key) if key.node == bounded_identity)
    )));
}

#[trace("FR-710-AC-24", "TC-1942")]
#[test]
fn record_and_interface_collection_fields_use_shared_element_lowering() {
    for (declaration, owner, fields) in [
        (
            "record Row { members: Sequence<Boolean>[2,2]; }",
            "Row",
            vec![("members", 2, Some(2), true, false)],
        ),
        (
            "interface Ports { sequence: Sequence<Boolean>[2,2]; members: Set<Boolean>[1,4]; ordered: OrderedSet<Boolean>[0,5]; plain: Boolean; }",
            "Ports",
            vec![
                ("sequence", 2, Some(2), true, false),
                ("members", 1, Some(4), false, true),
                ("ordered", 0, Some(5), true, true),
                ("plain", 1, Some(1), false, false),
            ],
        ),
    ] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\ndomain \"example/interface\";\n{declaration}\n"
        );
        let parsed = fsl_forms::cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("agent-ix", "test:shared-collection-field"),
            "collection-field.fsl",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("record or interface collection fixture parses");
        let compiled = compile_model_unit(&parsed, ModelNormalizationLimits::default())
            .expect("record or interface collection field compiles");
        let packages = package_input([compiled.bytes()]).expect("document is package input");
        let (selection, document) = admit(
            "example/interface",
            &packages,
            ModelNormalizationLimits::default().intake,
        )
        .expect("FR-154 admits record or interface collection field");
        let domain =
            read_domain_package(selection, &document).expect("admitted records are readable");
        for (name, lower, upper, ordered, unique) in fields {
            let field_identity = format!("ix://example/interface/{owner}/{name}");
            assert!(domain.records.iter().any(|record| matches!(
                record,
                DomainPackageRecord::FieldMember(field)
                    if field.key.node == field_identity
                        && field.value_type == ValueTypeRef::Native(NativeValueType::Boolean)
                        && field.multiplicity.lower == lower
                        && field.multiplicity.upper == upper
                        && field.multiplicity.ordered == ordered
                        && field.multiplicity.unique == unique
            )), "{owner}.{name} retains its lowering flags and bounds");
        }
    }
}

#[trace("FR-710-AC-24", "TC-1942")]
#[test]
fn operation_option_identities_are_injective_across_owner_and_name_splits() {
    let source = r#"language "ix:native" edition "1-draft";
domain "example/option-identities";
object Ring_A { operation pop(): Option<Boolean>; }
object Ring { operation A_pop(): Option<Boolean>; }
"#;
    let parsed = fsl_forms::cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "test:option-result-identities"),
        "option-identities.fsl",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("identity collision fixture parses");
    let compiled = compile_model_unit(&parsed, ModelNormalizationLimits::default())
        .expect("separately scoped option results compile");
    let packages = package_input([compiled.bytes()]).expect("document is package input");
    let (selection, document) = admit(
        "example/option-identities",
        &packages,
        ModelNormalizationLimits::default().intake,
    )
    .expect("FR-154 admits both option result nodes");
    let domain = read_domain_package(selection, &document).expect("admitted records are readable");
    let wire: serde_json::Value = serde_json::from_slice(compiled.bytes()).unwrap();
    let expected = [
        (
            "Ring_A",
            "pop",
            "ix://example/option-identities/operation-option-result-6-Ring_A-3-pop",
        ),
        (
            "Ring",
            "A_pop",
            "ix://example/option-identities/operation-option-result-4-Ring-5-A_pop",
        ),
    ];
    for (owner, operation_name, identity) in expected {
        let owner_type = wire["types"]
            .as_array()
            .unwrap()
            .iter()
            .find(|node| node["identity"] == format!("ix://example/option-identities/{owner}"))
            .expect("owner object is emitted");
        let operation = owner_type["operations"]
            .as_array()
            .unwrap()
            .iter()
            .find(|node| node["name"] == operation_name)
            .expect("operation is emitted");
        assert_eq!(operation["returns"]["typeRef"], identity);
        assert!(domain.records.iter().any(|record| matches!(
            record,
            DomainPackageRecord::OperationMember(found)
                if found.key.node == format!("ix://example/option-identities/{owner}/{operation_name}")
                    && matches!(found.result.as_ref().map(|result| &result.value_type),
                        Some(ValueTypeRef::Package(key)) if key.node == identity)
        )));
        assert!(wire["types"]
            .as_array()
            .unwrap()
            .iter()
            .any(|node| { node["identity"] == identity && node["kind"] == "option" }));
    }
}

#[trace("FR-710-AC-24", "TC-1942")]
#[test]
fn shared_field_reader_refuses_event_machine_and_process_second_suffixes() {
    for (declaration, field) in [
        (
            "event Notice { items: Sequence<Boolean>? [0,3]; timestamp: Timestamp; occurs timestamp; }",
            "items: Sequence<Boolean>? [0,3];",
        ),
        (
            "process Flow { items: Sequence<Boolean>? [0,3]; step start: begin; }",
            "items: Sequence<Boolean>? [0,3];",
        ),
        (
            "machine Controller { items: Sequence<Boolean>? [0,3]; states (Ready); transition Ready -> Ready on start; }",
            "items: Sequence<Boolean>? [0,3];",
        ),
    ] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\ndomain \"example/routes\";\n{declaration}\n"
        );
        let parsed = fsl_forms::cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("agent-ix", "test:shared-field-route"),
            "route.fsl",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("route fixture parses");
        let diagnostics = compile_model_unit_with_causes(&parsed, ModelNormalizationLimits::default())
            .expect_err("second collection multiplicity is unpreserved");
        assert_eq!(diagnostics.len(), 1);
        let diagnostic = &diagnostics[0];
        assert_eq!(diagnostic.code, fsl_foundation::Code::InvalidModelBinding);
        assert_eq!(diagnostic.cause().as_str(), "unpreserved-model-meaning");
        let span = diagnostic.byte_span().expect("refusal is located");
        let field_start = source.find(field).unwrap();
        let suffix = source[field_start..].find("[0,3]").unwrap() + field_start;
        assert_eq!(span.start, suffix);
        assert_eq!(&source.as_bytes()[span.start..span.end], b"[");
        assert!(diagnostic.message.contains("one admitted field multiplicity"));
    }
}
