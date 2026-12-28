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

#[trace("FR-710-AC-21", "TC-1942")]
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

#[trace("FR-710-AC-22", "TC-1942")]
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
