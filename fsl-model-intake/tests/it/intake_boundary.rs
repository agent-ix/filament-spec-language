// SPDX-License-Identifier: AGPL-3.0-or-later
//! FCD parsing and validation stay at the model-intake adapter boundary.

use crate::bounded::{package_input, parse_document, parse_document_with_causes, read_records};
use crate::kernel::{normalize_with_steps, read_domain_package};
use filament_exact::Integer;
use fsl_foundation::Code;
use fsl_model_intake::IntakeLimits;
use fsl_semantics::model::domain_package::{DomainPackageRecord, ScalarValueDomain};
use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const HANDOFF_FIXTURE: &str =
    include_str!("../../../examples/checked-handoff/model.semantic-ir.json");
const HANDOFF_PACKAGE: &str = "agent-ix/checked-handoff";
const RATIO: &str = "ix://agent-ix/checked-handoff/Ratio";

fn boundary_document() -> Value {
    let mut document: Value = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .expect("authored boundary fixture");
    document["types"].as_array_mut().expect("types").truncate(2);
    document["types"][1]["supertypes"] = json!([]);
    document
}

fn boundary_type(name: &str, kind: Value) -> Value {
    let mut node = boundary_document()["types"][0].clone();
    node["identity"] = json!(format!("ix://acme/orders/{name}"));
    node["kind"] = kind;
    node.as_object_mut().expect("type").remove("fields");
    node.as_object_mut().expect("type").remove("operations");
    node.as_object_mut().expect("type").remove("supertypes");
    node
}

#[trace("FR-056-AC-2", "FR-056-AC-19")]
#[test]
fn model_intake_boundary_keeps_each_abstract_reader_diagnostic() {
    let mut document = boundary_document();
    parse_document(document.to_string().as_bytes(), IntakeLimits::default())
        .expect("valid reader setup");
    for node in document["types"].as_array_mut().expect("types") {
        node["abstract"] = json!("yes");
    }
    let refusals =
        parse_document_with_causes(document.to_string().as_bytes(), IntakeLimits::default())
            .expect_err("non-boolean abstract refuses at the byte reader");
    let refusals: Vec<_> = refusals.iter().collect();
    assert_eq!(refusals.len(), 2, "{refusals:?}");
    for (index, refusal) in refusals.iter().enumerate() {
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert!(refusal
            .detail
            .contains("agent-ix.semantic-ir.SCHEMA_VIOLATION"));
        assert!(refusal
            .detail
            .contains(&format!("/ir/types/{index}/abstract")));
        assert!(matches!(&refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if node == document["types"][index]["identity"].as_str().expect("identity")
                    && member.to_string() == "TypeDefinition.abstract"));
    }
}

#[trace("FR-056-AC-16")]
#[test]
fn model_intake_boundary_keeps_integer_operand_reader_diagnostic() {
    let mut document = boundary_document();
    let mut scalar = boundary_type("Wide", document["types"][0]["kind"].clone());
    document["constructs"][0]["construct"]["meaning"] =
        json!("filament.meaning.model.value-type/v1");
    scalar["scalar"] = json!("integer");
    scalar["constraints"] = json!([
        {"identity": "ix://acme/orders/Wide/constraints/min", "keyword": "min", "operands": {"value": "0"},
            "appliesTo":"ix://filament/native/Integer", "diagnosticCode":"bound.min", "origin": scalar["origin"].clone()},
        {"identity": "ix://acme/orders/Wide/constraints/max", "keyword": "max", "operands": {"value": "1000"},
            "appliesTo":"ix://filament/native/Integer", "diagnosticCode":"bound.max", "origin": scalar["origin"].clone()}
    ]);
    document["types"] = json!([scalar]);
    parse_document(document.to_string().as_bytes(), IntakeLimits::default())
        .expect("string bound is valid");
    for (position, number) in [(0, 0), (1, 1000)] {
        let mut invalid = document.clone();
        invalid["types"][0]["constraints"][position]["operands"]["value"] = json!(number);
        let refusal = parse_document(invalid.to_string().as_bytes(), IntakeLimits::default())
            .expect_err("a number is not an Integer operand string");
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert!(
            refusal
                .detail
                .contains("agent-ix.semantic-ir.INVALID_OPERAND"),
            "{refusal:?}"
        );
        assert!(
            refusal.detail.contains(&format!(
                "/ir/types/0/constraints/{position}/operands/value"
            )),
            "{refusal:?}"
        );
    }
}

#[trace("FSpec-FR-154-AC-40", "FSpec-FR-154-AC-41", "FR-056-AC-10")]
#[test]
fn model_intake_boundary_refuses_option_and_presence_defects_through_package_input() {
    let mut valid = boundary_document();
    let mut option = boundary_type("OptInt", json!("option"));
    option["inner"] = json!("ix://filament/native/Integer");
    valid["types"].as_array_mut().expect("types").push(option);
    valid["types"][0]["fields"][0]["typeRef"] = json!("ix://acme/orders/OptInt");
    package_input([valid.to_string().as_bytes()]).expect("required Option<Integer> is valid");
    for inner in [
        Value::Null,
        json!(7),
        json!({}),
        json!([]),
        json!(["ix://filament/native/Integer"]),
        json!([
            "ix://filament/native/Integer",
            "ix://filament/native/Boolean"
        ]),
        json!(""),
        json!("Integer"),
        json!("ix://filament/native/Clock"),
        json!("ix://acme/orders/OptInt"),
    ] {
        let mut document = valid.clone();
        let clock = inner == json!("ix://filament/native/Clock");
        document["types"][2]["inner"] = inner;
        let refusal =
            package_input([document.to_string().as_bytes()]).expect_err("invalid inner refuses");
        assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
        if clock {
            assert!(
                refusal.detail.contains("INVALID_OPTION_INNER"),
                "{refusal:?}"
            );
        }
        assert!(
            matches!(&refusal.cause, ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
            if node == "ix://acme/orders/OptInt" && member.to_string() == "TypeDefinition.inner"),
            "{refusal:?}"
        );
    }
    for presence in [
        None,
        Some(Value::Null),
        Some(json!("maybe")),
        Some(json!("optional")),
    ] {
        let mut document = valid.clone();
        let absent = presence.is_none();
        let field = document["types"][0]["fields"][0]
            .as_object_mut()
            .expect("field");
        field.remove("presence");
        if let Some(presence) = presence {
            field.insert("presence".to_owned(), presence);
        }
        let refusal =
            package_input([document.to_string().as_bytes()]).expect_err("invalid presence refuses");
        assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
        let expected_member = if absent {
            "TypeDefinition.fields[0]"
        } else {
            "TypeDefinition.fields[0].presence"
        };
        assert!(
            matches!(&refusal.cause, ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
            if node == "ix://acme/orders/Widget/code" && member.to_string() == expected_member),
            "{refusal:?}"
        );
    }
}

#[trace("FR-056-AC-5", "FR-056-AC-38", "FR-056-AC-3")]
#[test]
fn model_intake_boundary_refuses_field_origin_and_record_defects_through_package_input() {
    let valid = boundary_document();
    let admitted = parse_document(valid.to_string().as_bytes(), IntakeLimits::default())
        .expect("valid fixture");
    read_records("acme/orders", &admitted).expect("valid setup reaches FSL semantics");
    let mut missing_origin = valid.clone();
    missing_origin["types"][0]["fields"][0]
        .as_object_mut()
        .expect("field")
        .remove("origin");
    let refusal =
        package_input([missing_origin.to_string().as_bytes()]).expect_err("origin is required");
    assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
    assert!(refusal.detail.contains("origin"), "{refusal:?}");
    let mut text_profile = valid.clone();
    text_profile["types"][0]["fields"][0]["typeRef"] = json!("ix://filament/native/String");
    text_profile["types"][0]["fields"][0]["textProfile"] = json!("nfc");
    let refusal = read_package_records(&text_profile).expect_err("String cannot carry textProfile");
    assert!(
        refusal.iter().any(|r| r.detail.contains("textProfile")),
        "{refusal:?}"
    );
    let mut record = valid;
    record["constructs"][0]["construct"]["meaning"] =
        json!("filament.meaning.model.record-value-type/v1");
    record["constructs"][0]["construct"]["members"] = json!({"identityFields":"optional"});
    record["types"].as_array_mut().expect("types").truncate(1);
    read_package_records(&record).expect("a record with fields is a valid setup");
    record["types"][0]["operations"] = json!([{"identity":"ix://acme/orders/Widget/close", "name":"close", "params":[], "pre":[], "post":[],
        "origin": record["types"][0]["origin"].clone()}]);
    let refusal = read_package_records(&record).expect_err("record operation is not admitted");
    assert!(
        refusal.iter().any(|r| r.code == Code::UnsupportedConstruct),
        "{refusal:?}"
    );
}

#[trace("FSpec-FR-208-AC-8", "FSpec-FR-208-AC-12")]
#[test]
fn model_intake_boundary_does_not_resolve_forbidden_namespace_supertypes() {
    let mut document = boundary_document();
    let kind = json!({"module":"acme/orders", "name":"context"});
    let mut namespace = boundary_type("Scope", kind.clone());
    let mut construct = document["constructs"][0].clone();
    construct["kind"] = kind.clone();
    construct["construct"]["meaning"] = json!("filament.meaning.model.namespace/v1");
    construct["construct"]["members"] = json!({"members":"required", "vocabulary":"required"});
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(construct);
    namespace["members"] = json!(["ix://acme/orders/Widget"]);
    namespace["vocabulary"] = json!([]);
    let mut parent = boundary_type("ParentScope", kind);
    parent["members"] = json!(["ix://acme/orders/Gadget"]);
    parent["vocabulary"] = json!([]);
    document["types"]
        .as_array_mut()
        .expect("types")
        .push(namespace);
    document["types"]
        .as_array_mut()
        .expect("types")
        .push(parent);
    read_package_records(&document).expect("a namespace with its object member is a valid setup");
    document["types"][2]["supertypes"] = json!(["ix://acme/orders/ParentScope"]);
    let refusals =
        read_package_records(&document).expect_err("namespace supertypes are unsupported");
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert!(
        matches!(&refusals[0].cause, ModelRefusalCause::UnsupportedDeclarationForm { node, what, .. }
        if node == "ix://acme/orders/Scope" && what.ends_with(":supertypes")),
        "{refusals:?}"
    );
    document["types"][2]["supertypes"] = json!(["ix://acme/orders/Ghost"]);
    let refusal = package_input([document.to_string().as_bytes()])
        .expect_err("the shared reader sees the unresolved supertype first");
    assert_reader_missing(
        &refusal,
        "ix://acme/orders/Scope",
        "ix://acme/orders/Ghost",
        "/types/2/supertypes/0",
        "TypeDefinition.supertypes[0]",
        &document["types"][2]["origin"],
        "UNRESOLVED_CONSTRUCT_REF",
    );
}

fn read_package_records(document: &Value) -> Result<Vec<DomainPackageRecord>, Vec<ModelRefusal>> {
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::intake::admit;
    use fsl_semantics::model::normalize::NormalizeOutcome;
    let bytes = document.to_string();
    let input = package_input([bytes.as_bytes()]).map_err(|r| vec![r])?;
    let (selection, admitted) =
        admit("acme/orders", &input, IntakeLimits::default()).map_err(|r| vec![r])?;
    let package = read_domain_package(selection, &admitted)?;
    match normalize_with_steps(&package, ModelNormalizationLimits::default()).0 {
        NormalizeOutcome::Completed(_) => Ok(package.records),
        NormalizeOutcome::Refused(refusals) => Err(refusals.iter().cloned().collect()),
        NormalizeOutcome::Incomplete(incomplete) => {
            panic!("boundary setup must complete: {incomplete:?}")
        }
        NormalizeOutcome::Stopped(stop) => {
            panic!("boundary setup must not stop: {stop:?}")
        }
    }
}

fn option_boundary_document() -> Value {
    let mut document = boundary_document();
    let mut option = boundary_type("OptInt", json!("option"));
    option["inner"] = json!("ix://filament/native/Integer");
    let mut alias = boundary_type("AliasOpt", json!("alias"));
    alias["target"] = json!("ix://acme/orders/OptInt");
    document["types"]
        .as_array_mut()
        .expect("types")
        .extend([option, alias]);
    document["types"][0]["fields"][0]["typeRef"] = json!("ix://acme/orders/OptInt");
    read_package_records(&document).expect("valid normalized Option boundary control");
    document
}

fn option_constraint(subject: &str) -> Value {
    let origin = boundary_document()["types"][0]["origin"].clone();
    json!({"identity":"ix://acme/orders/Widget/constraints/min", "keyword":"min",
        "operands":{"value":"0"}, "appliesTo":subject,
        "diagnosticCode":"bound.min", "origin":origin})
}

#[trace("FSpec-FR-154-AC-41")]
#[test]
fn model_intake_boundary_refuses_every_forbidden_option_member() {
    let valid = option_boundary_document();
    for (member, value) in [
        ("fields", json!([])),
        ("identityFields", json!([])),
        ("operations", json!([])),
        ("relationships", json!([])),
        ("supertypes", json!([])),
        ("clauses", json!([])),
        ("positions", json!([])),
        ("variants", json!([])),
        ("items", json!("ix://filament/native/Integer")),
        ("keys", json!("ix://filament/native/Integer")),
        ("values", json!("ix://filament/native/Integer")),
        ("bound", json!({"lower":0})),
        ("target", json!("ix://filament/native/Integer")),
        (
            "constraints",
            json!([option_constraint("ix://filament/native/Integer")]),
        ),
    ] {
        let mut document = valid.clone();
        document["types"][2][member] = value;
        let result = read_package_records(&document).expect_err("forbidden Option member refuses");
        assert_eq!(result.len(), 1, "{member}: {result:?}");
        assert_eq!(
            result[0].code,
            Code::InvalidModelBinding,
            "{member}: {result:?}"
        );
        assert!(
            matches!(&result[0].cause,
            ModelRefusalCause::IntakeMalformedDeclaration { node, member: path, .. }
                if node == "ix://acme/orders/OptInt"
                    && path.to_string() == format!("TypeDefinition.{member}")),
            "{member}: {result:?}"
        );
    }
}

#[trace("FSpec-FR-154-AC-40", "FSpec-FR-154-AC-41", "FR-056-AC-5")]
#[test]
fn model_intake_boundary_refuses_option_subjects_and_missing_inners() {
    let valid = option_boundary_document();
    for subject in ["ix://acme/orders/OptInt", "ix://acme/orders/AliasOpt"] {
        let mut document = valid.clone();
        document["types"][0]["constraints"] = json!([option_constraint(subject)]);
        let result =
            read_package_records(&document).expect_err("Option constraint subject refuses");
        assert_eq!(result.len(), 1, "{result:?}");
        assert_eq!(result[0].code, Code::InvalidModelBinding, "{result:?}");
        assert!(
            matches!(&result[0].cause,
            ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if node == "ix://acme/orders/Widget"
                    && member.to_string() == "TypeDefinition.constraints[0].appliesTo"),
            "{result:?}"
        );

        assert!(
            result[0].detail.contains("CONSTRAINT_NOT_APPLICABLE"),
            "{result:?}"
        );
        assert!(
            result[0].detail.contains("/ir/types/0/constraints/0"),
            "{result:?}"
        );
        let mut document = valid.clone();
        let mut reference = boundary_type("RefOpt", json!("reference"));
        reference["target"] = json!("ix://filament/native/Clock");
        document["types"]
            .as_array_mut()
            .expect("types")
            .push(reference);
        read_package_records(&document).expect("valid Clock reference control");
        document["types"][4]["target"] = json!(subject);
        let result = read_package_records(&document).expect_err("Option reference target refuses");
        assert_eq!(result.len(), 1, "{result:?}");
        assert!(
            matches!(&result[0].cause,
            ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if result[0].code == Code::InvalidModelBinding
                    && node == "ix://acme/orders/RefOpt"
                    && member.to_string() == "TypeDefinition.target"),
            "{result:?}"
        );
    }
    let mut document = valid;
    document["types"][2]["inner"] = json!("ix://acme/orders/Absent");
    let result = read_package_records(&document).expect_err("missing Option inner refuses");
    assert_eq!(result.len(), 1, "{result:?}");
    assert_reader_missing(
        &result[0],
        "ix://acme/orders/OptInt",
        "ix://acme/orders/Absent",
        "/types/2/inner",
        "TypeDefinition.inner",
        &document["types"][2]["origin"],
        "UNRESOLVED_OPTION_INNER",
    );
}

#[trace("FSpec-FR-154-AC-23", "FSpec-FR-154-AC-24")]
#[test]
fn model_intake_boundary_admits_clock_and_unit_aliases_and_refuses_missing_targets() {
    let mut document = boundary_document();
    let mut clock = boundary_type("Stopwatch", json!("alias"));
    clock["target"] = json!("ix://filament/native/Clock");
    let mut unit = boundary_type("Delay", json!("alias"));
    unit["target"] = json!("ix://filament/unit/ms");
    document["types"] = json!([clock, unit]);
    document["constructs"] = json!([]);
    let records = read_package_records(&document).expect("bare aliases reach real FSL intake");
    assert_eq!(records.len(), 2);
    document["types"][1]["target"] = json!("ix://acme/orders/Missing");
    let refusals = read_package_records(&document).expect_err("an absent alias target refuses");
    assert!(
        refusals.iter().any(|r| r.code == Code::MissingDeclaration),
        "{refusals:?}"
    );
    assert_reader_missing(
        &refusals[0],
        "ix://acme/orders/Delay",
        "ix://acme/orders/Missing",
        "/types/1/target",
        "TypeDefinition.target",
        &document["types"][1]["origin"],
        "UNRESOLVED_TYPE_REF",
    );
}

fn assert_reader_missing(
    refusal: &ModelRefusal,
    expected_node: &str,
    expected_reference: &str,
    expected_pointer: &str,
    expected_member: &str,
    expected_origin: &Value,
    diagnostic: &str,
) {
    assert_eq!(refusal.code, Code::MissingDeclaration, "{refusal:?}");
    assert!(
        matches!(&refusal.cause, ModelRefusalCause::IntakeMissingDeclaration { node, reference, origin, path, member }
        if node == expected_node && reference == expected_reference && origin == expected_origin
            && path.to_string() == expected_pointer && member.to_string() == expected_member),
        "{refusal:?}"
    );
    assert!(
        refusal
            .detail
            .contains(&format!("agent-ix.semantic-ir.{diagnostic}")),
        "{refusal:?}"
    );
    assert!(
        refusal.detail.contains(&format!("/ir{expected_pointer}")),
        "{refusal:?}"
    );
}

#[trace("FR-056-AC-5", "FR-056-AC-19", "FSpec-FR-208-AC-12")]
#[test]
fn model_intake_boundary_keeps_unresolved_construct_reader_locus() {
    let mut document = boundary_document();
    read_package_records(&document).expect("the unmodified package is admitted");
    document["types"][1]["supertypes"] = json!(["ix://acme/orders/Ghost"]);
    let refusal = package_input([document.to_string().as_bytes()])
        .expect_err("the reader refuses a missing supertype");
    assert_reader_missing(
        &refusal,
        "ix://acme/orders/Gadget",
        "ix://acme/orders/Ghost",
        "/types/1/supertypes/0",
        "TypeDefinition.supertypes[0]",
        &document["types"][1]["origin"],
        "UNRESOLVED_CONSTRUCT_REF",
    );
}

/// TC-145 step 5: a relationship target end naming an artifact id absent
/// from the package refuses `missing_declaration`/`missing-name` at the
/// relationship, its origin and `targetEnd.type`; a target end naming a
/// relationship node stays `invalid_model_binding`/`malformed-declaration`.
#[trace("TC-145", "FR-056-AC-5", "FR-056-AC-19", "FSpec-FR-154-AC-10")]
#[test]
fn model_intake_boundary_keeps_dangling_relationship_target_locus() {
    let relationship = |identity: &str, target: &str| {
        json!({
            "identity": identity, "category": "structural", "composite": false,
            "direction": "source-to-target",
            "origin": {"source": {"sourceIdentity": "ix://acme/orders/spec",
                "path": "orders/Gadget.md", "startLine": 4, "startColumn": 3}},
            "sourceEnd": {"role": "holds", "type": "ix://acme/orders/Gadget",
                "multiplicity": {"lower": 0, "ordered": false, "unique": true}},
            "targetEnd": {"type": target,
                "multiplicity": {"lower": 0, "ordered": false, "unique": true}},
        })
    };
    let mut document = boundary_document();
    document["types"][1]["relationships"] = json!([relationship(
        "ix://acme/orders/relationship/Gadget-holds-Widget",
        "ix://acme/orders/Widget"
    )]);
    package_input([document.to_string().as_bytes()]).expect("the resolved target is admitted");

    let dangling = "ix://acme/orders/relationship/Gadget-holds-Absent";
    document["types"][1]["relationships"] =
        json!([relationship(dangling, "ix://acme/orders/Absent")]);
    let refusal = package_input([document.to_string().as_bytes()])
        .expect_err("the reader refuses a dangling relationship target");
    assert_reader_missing(
        &refusal,
        dangling,
        "ix://acme/orders/Absent",
        "/types/1/relationships/0/targetEnd/type",
        "TypeDefinition.relationships[0].targetEnd.type",
        &document["types"][1]["relationships"][0]["origin"],
        "UNRESOLVED_RELATIONSHIP_TARGET",
    );

    let to_relationship = "ix://acme/orders/relationship/Gadget-holds-Self";
    document["types"][1]["relationships"] = json!([relationship(to_relationship, to_relationship)]);
    let refusal = package_input([document.to_string().as_bytes()])
        .expect_err("a target end naming a relationship node is malformed");
    assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
    assert!(
        matches!(&refusal.cause, ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
            if node == to_relationship
                && member.to_string() == "TypeDefinition.relationships[0].targetEnd.type"),
        "{refusal:?}"
    );
}

/// A relationship of `owner` (`Widget` or `Gadget`) from `owner` to `target`
/// whose target end has the multiplicity `[lower, upper]`.
fn ordered_relationship(
    identity: &str,
    owner: &str,
    target: &str,
    lower: u64,
    upper: u64,
) -> Value {
    json!({
        "identity": identity, "category": "structural", "composite": false,
        "direction": "source-to-target",
        "origin": {"source": {"sourceIdentity": "ix://acme/orders/spec",
            "path": format!("orders/{owner}.md"), "startLine": 4, "startColumn": 3}},
        "sourceEnd": {"role": "holds", "type": format!("ix://acme/orders/{owner}"),
            "multiplicity": {"lower": 0, "ordered": false, "unique": true}},
        "targetEnd": {"role": "held", "type": target,
            "multiplicity": {"lower": lower, "upper": upper, "ordered": false, "unique": true}},
    })
}

/// The summary refusal of `document` and the first entry of its retained
/// refusal list, which must agree.
fn summary_and_first_cause(document: &Value) -> ModelRefusal {
    let summary = package_input([document.to_string().as_bytes()])
        .expect_err("the relationship declaration refuses");
    let causes =
        parse_document_with_causes(document.to_string().as_bytes(), IntakeLimits::default())
            .expect_err("the relationship declaration refuses");
    let first = causes.iter().next().expect("a refusal list is not empty");
    assert_eq!(first.code, summary.code, "{summary:?} / {first:?}");
    assert_eq!(first.cause, summary.cause, "{summary:?} / {first:?}");
    summary
}

/// FSpec FR-154-AC-10 (TC-280 `relationship_document_cases`): within one
/// relationship declaration the refusals report in the order malformed
/// declaration, unresolved end type, duplicate identity, reversed
/// multiplicity; `lower > upper` alone refuses
/// `invalid_model_binding`/`unpreserved-model-meaning`. Each pair below holds
/// both failures, and the earlier kind is the reported refusal, at the intake
/// summary and first in the retained refusal list.
#[trace("FSpec-FR-154-AC-10", "FR-056-AC-5", "FR-056-AC-19")]
#[test]
fn model_intake_boundary_orders_relationship_refusals_by_fr_154_kind() {
    let gadget = "ix://acme/orders/relationship/Gadget-holds-Widget";
    let absent = "ix://acme/orders/Absent";
    let widget = "ix://acme/orders/Widget";
    let mut document = boundary_document();
    document["types"][1]["relationships"] =
        json!([ordered_relationship(gadget, "Gadget", widget, 0, 1)]);
    package_input([document.to_string().as_bytes()]).expect("the relationship is admitted");

    // relationship-end-multiplicity-reversed: lower > upper alone.
    let mut reversed = document.clone();
    reversed["types"][1]["relationships"] =
        json!([ordered_relationship(gadget, "Gadget", widget, 3, 2)]);
    let refusal = summary_and_first_cause(&reversed);
    assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
    assert!(
        matches!(&refusal.cause, ModelRefusalCause::UnpreservedModelMeaning { node, member, .. }
            if node == gadget
                && member.to_string() == "TypeDefinition.relationships[0].targetEnd.multiplicity"),
        "{refusal:?}"
    );

    // relationship-unresolved-end-type-beats-reversed-multiplicity.
    let mut unresolved = document.clone();
    unresolved["types"][1]["relationships"] =
        json!([ordered_relationship(gadget, "Gadget", absent, 3, 2)]);
    let refusal = summary_and_first_cause(&unresolved);
    assert_reader_missing(
        &refusal,
        gadget,
        absent,
        "/types/1/relationships/0/targetEnd/type",
        "TypeDefinition.relationships[0].targetEnd.type",
        &unresolved["types"][1]["relationships"][0]["origin"],
        "UNRESOLVED_RELATIONSHIP_TARGET",
    );

    // relationship-malformed-role-beats-unresolved-end-type.
    let mut malformed = document.clone();
    malformed["types"][1]["relationships"] =
        json!([ordered_relationship(gadget, "Gadget", absent, 0, 1)]);
    malformed["types"][1]["relationships"][0]["targetEnd"]["role"] = json!("");
    let refusal = summary_and_first_cause(&malformed);
    assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
    assert!(
        matches!(&refusal.cause, ModelRefusalCause::IntakeMalformedDeclaration { node, .. }
            if node == gadget),
        "{refusal:?}"
    );

    // relationship-duplicate-identity-beats-reversed-multiplicity: the
    // identity is repeated under an earlier owner, and the later declaration
    // also reverses its target multiplicity.
    let mut duplicate = document;
    duplicate["types"][0]["relationships"] =
        json!([ordered_relationship(gadget, "Widget", widget, 0, 1)]);
    duplicate["types"][1]["relationships"] =
        json!([ordered_relationship(gadget, "Gadget", widget, 3, 2)]);
    let refusal = summary_and_first_cause(&duplicate);
    assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
    assert!(
        matches!(&refusal.cause, ModelRefusalCause::ConflictingBinding { key, .. }
            if key.node == gadget),
        "{refusal:?}"
    );
}

/// FR-056-AC-73's duplicate-identity shape and FSpec FR-154-AC-14: an
/// operation whose second parameter repeats both the first one's identity
/// and its name refuses once, `invalid_model_binding`/`conflicting-binding`,
/// at intake (the summary) and first in the retained refusal list. A field
/// that repeats an earlier field's identity while its name is schema-invalid
/// remains `malformed-declaration`: FCD's schema layer preempts identity
/// diagnostics, and FR-154-AC-14's name exception is specific to parameters.
#[trace("FR-056-AC-73", "FR-056-AC-19", "FSpec-FR-154-AC-14")]
#[test]
fn model_intake_boundary_reports_a_repeated_member_identity_before_its_name() {
    let document = boundary_document();
    let origin = document["types"][0]["origin"].clone();
    let parameter = json!({
        "identity": "ix://acme/orders/Widget/op0/first", "name": "same",
        "typeRef": "ix://filament/native/Integer", "presence": "required",
        "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": origin
    });
    let mut repeated_parameter = document.clone();
    repeated_parameter["types"][0]["operations"] = json!([{
        "identity": "ix://acme/orders/Widget/op0", "name": "op0",
        "params": [parameter.clone(), parameter],
        "returns": {"typeRef": "ix://filament/native/Integer", "nullable": false,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}},
        "pre": [], "post": [], "origin": origin,
        "frame": {"modifies": [], "creates": [], "deletes": []}
    }]);
    let refusal = summary_and_first_cause(&repeated_parameter);
    assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
    assert!(
        matches!(&refusal.cause, ModelRefusalCause::ConflictingBinding { key, .. }
            if key.node == "ix://acme/orders/Widget/op0/first"),
        "{refusal:?}"
    );

    let mut repeated_field = document;
    let field = repeated_field["types"][0]["fields"][0].clone();
    repeated_field["types"][0]["fields"][0]["name"] = json!("");
    repeated_field["types"][0]["fields"]
        .as_array_mut()
        .expect("fields")
        .push(field.clone());
    let refusal = summary_and_first_cause(&repeated_field);
    assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
    assert!(
        matches!(
            &refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { .. }
        ),
        "{refusal:?}"
    );
    assert!(refusal.detail.contains("SCHEMA_VIOLATION"), "{refusal:?}");
}

/// FSpec FR-154-AC-14's duplicate parameter identity suppresses both colliding
/// parameter-name diagnostics, while unrelated schema refusals remain in the
/// grouped reader list and summary follows its first entry.
#[trace("FR-056-AC-19", "FSpec-FR-154-AC-14")]
#[test]
fn repeated_parameter_identity_suppresses_names_without_dropping_other_schema_refusals() {
    let mut document = boundary_document();
    let origin = document["types"][0]["origin"].clone();
    let parameter = json!({
        "identity": "ix://acme/orders/Widget/op0/first", "name": "first",
        "typeRef": "ix://filament/native/Integer", "presence": "required",
        "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": origin
    });
    let mut malformed_name = parameter.clone();
    malformed_name["name"] = json!("");
    document["types"][0]["operations"] = json!([{
        "identity": "ix://acme/orders/Widget/op0", "name": "op0",
        "params": [malformed_name, parameter],
        "returns": {"typeRef": "ix://filament/native/Integer", "nullable": false,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}},
        "pre": [], "post": [], "origin": origin,
        "frame": {"modifies": [], "creates": [], "deletes": []}
    }]);
    document["types"][0]["abstract"] = json!("yes");
    let bytes = document.to_string();
    let summary = parse_document(bytes.as_bytes(), IntakeLimits::default())
        .expect_err("the unrelated type-level schema defect remains");
    let refusals = parse_document_with_causes(bytes.as_bytes(), IntakeLimits::default())
        .expect_err("the grouped parser retains both the identity and unrelated defect");
    let refusals: Vec<_> = refusals.iter().collect();
    assert_eq!(refusals.len(), 2, "{refusals:?}");
    assert_eq!(summary.code, refusals[0].code, "{refusals:?}");
    assert_eq!(summary.cause, refusals[0].cause, "{refusals:?}");
    assert!(
        refusals.iter().any(|refusal| matches!(
            &refusal.cause,
            ModelRefusalCause::ConflictingBinding { key, member: Some(member) }
                if key.node == "ix://acme/orders/Widget/op0/first"
                    && member.to_string() == "TypeDefinition.operations[0].params[1]"
        )),
        "{refusals:?}"
    );
    assert!(
        refusals.iter().any(|refusal| matches!(
            &refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { member, .. }
                if member.to_string() == "TypeDefinition.abstract"
        )),
        "{refusals:?}"
    );
}

#[trace("FR-056-AC-5", "FR-056-AC-19", "FSpec-FR-208-AC-12")]
#[test]
fn model_intake_boundary_keeps_dangling_clause_reader_locus() {
    let mut document = boundary_document();
    document["types"][0]["operations"] = json!([{
        "identity":"ix://acme/orders/Widget/note", "name":"note", "params":[],
        "pre":[], "post":[], "origin": document["types"][0]["origin"].clone()
    }]);
    read_package_records(&document).expect("the unbound operation is admitted");
    document["types"][0]["operations"][0]["pre"] = json!(["AbsentClause"]);
    let refusal = package_input([document.to_string().as_bytes()])
        .expect_err("the reader refuses a dangling clause binding");
    assert_reader_missing(
        &refusal,
        "ix://acme/orders/Widget/note",
        "AbsentClause",
        "/types/0/operations/0/pre/0",
        "Operation.pre[0]",
        &document["types"][0]["origin"],
        "DANGLING_CLAUSE_REF",
    );
}

#[trace("FR-056-AC-65", "FSpec-FR-154-AC-40")]
#[test]
fn model_intake_boundary_refuses_double_optional_parameters_through_package_input() {
    let mut document = boundary_document();
    let mut option = boundary_type("OptInt", json!("option"));
    option["inner"] = json!("ix://filament/native/Integer");
    document["types"]
        .as_array_mut()
        .expect("types")
        .push(option);
    let mut parameter = document["types"][0]["fields"][0].clone();
    parameter["identity"] = json!("ix://acme/orders/Widget/note/value");
    parameter["name"] = json!("value");
    parameter["typeRef"] = json!("ix://acme/orders/OptInt");
    let mut first = parameter.clone();
    first["identity"] = json!("ix://acme/orders/Widget/note/first");
    first["name"] = json!("first");
    let origin = json!({"source":{"sourceIdentity":"ix://acme/orders/operation-source", "path":"operation.native",
        "startLine":11,"startColumn":4,"endLine":12,"endColumn":5}});
    document["types"][0]["operations"] = json!([{
        "identity":"ix://acme/orders/Widget/note", "name":"note", "params":[first, parameter],
        "pre":[], "post":[], "origin":origin.clone()
    }]);
    read_package_records(&document).expect("required Option parameter reaches semantic intake");
    let input = package_input([document.to_string().as_bytes()]).expect("valid provenance control");
    let (selection, admitted) =
        fsl_semantics::model::intake::admit("acme/orders", &input, IntakeLimits::default())
            .expect("valid operation admission");
    let package = read_domain_package(selection, &admitted).expect("operation origin is retained");
    assert_eq!(
        package
            .originals
            .iter()
            .find_map(
                |(key, declaration)| (key.node == "ix://acme/orders/Widget/note")
                    .then_some(&declaration.origin)
            ),
        Some(&origin)
    );
    for presence in [
        None,
        Some(Value::Null),
        Some(json!("maybe")),
        Some(json!("optional")),
    ] {
        let mut invalid = document.clone();
        let parameter = invalid["types"][0]["operations"][0]["params"][1]
            .as_object_mut()
            .expect("parameter");
        parameter.remove("presence");
        if let Some(value) = presence {
            parameter.insert("presence".to_owned(), value);
        }
        let refusals =
            parse_document_with_causes(invalid.to_string().as_bytes(), IntakeLimits::default())
                .expect_err("invalid parameter presence refuses");
        let result: Vec<_> = refusals.iter().collect();
        assert_eq!(result.len(), 1, "{result:?}");
        assert_operation_parameter_presence(result[0]);
        let summary = package_input([invalid.to_string().as_bytes()])
            .expect_err("summary retains the same cause");
        assert_eq!(summary.cause, result[0].cause);
    }
    let mut sourced = document.clone();
    sourced["types"][0]["operations"][0]["params"][1]["origin"] = json!({"source":{
        "sourceIdentity":"ix://acme/orders/parameter-source", "path":"parameter.native",
        "startLine":31,"startColumn":2,"endLine":32,"endColumn":3}});
    read_package_records(&sourced).expect("a parameter may carry its own authored source");
    sourced["types"][0]["operations"][0]["params"][1]["presence"] = json!("optional");
    let sourced =
        parse_document_with_causes(sourced.to_string().as_bytes(), IntakeLimits::default())
            .expect_err("presence still belongs to the operation's source");
    assert_eq!(sourced.iter().count(), 1, "{sourced:?}");
    for refusal in sourced.iter() {
        assert_operation_parameter_presence(refusal);
    }
    let parameter = document["types"][0]["operations"][0]["params"][1]
        .as_object_mut()
        .expect("parameter");
    parameter.remove("name");
    parameter.remove("presence");
    let ambiguous =
        parse_document_with_causes(document.to_string().as_bytes(), IntakeLimits::default())
            .expect_err("an earlier missing name keeps its reader diagnostic");
    assert_eq!(ambiguous.iter().count(), 1, "{ambiguous:?}");
    for refusal in ambiguous.iter() {
        assert!(
            matches!(&refusal.cause, ModelRefusalCause::IntakeMalformedDeclaration {member,..}
            if member.to_string()=="TypeDefinition.operations[0].params[1]"),
            "{refusal:?}"
        );
        assert!(refusal.detail.contains("SCHEMA_VIOLATION"), "{refusal:?}");
        assert!(
            refusal.detail.contains("required member name"),
            "{refusal:?}"
        );
        assert!(
            refusal.detail.contains("/ir/types/0/operations/0/params/1"),
            "{refusal:?}"
        );
    }
    document["types"][0]["operations"][0]["params"][1] = Value::Null;
    let malformed =
        parse_document_with_causes(document.to_string().as_bytes(), IntakeLimits::default())
            .expect_err("a non-object parameter keeps its binder refusal");
    assert_eq!(malformed.iter().count(), 1, "{malformed:?}");
    assert!(
        malformed.iter().all(|refusal| matches!(&refusal.cause,
        ModelRefusalCause::IntakeMalformedDeclaration {member,..}
            if member.to_string()=="TypeDefinition.operations[0].params[1]")),
        "{malformed:?}"
    );
}

fn assert_operation_parameter_presence(refusal: &ModelRefusal) {
    assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
    assert!(
        matches!(&refusal.cause,
        ModelRefusalCause::IntakeMalformedDeclaration { node, member, artifact:Some(artifact), .. }
            if node == "ix://acme/orders/Widget/note"
                && member.to_string() == "Operation.params[1].presence"
                && artifact == "ix://acme/orders/operation-source"),
        "{refusal:?}"
    );
    assert!(
        refusal.detail.contains("/ir/types/0/operations/0/params/1"),
        "{refusal:?}"
    );
}

#[trace("FSpec-FR-154-AC-53", "FSpec-FR-154-AC-39", "FSpec-FR-154-AC-40")]
#[test]
fn model_intake_boundary_admits_options_over_clock_references_and_their_aliases() {
    for target in ["ix://filament/native/Clock", "ix://acme/orders/ClockAlias"] {
        let mut document = option_boundary_document();
        let mut clock = boundary_type("ClockAlias", json!("alias"));
        clock["target"] = json!("ix://filament/native/Clock");
        let mut reference = boundary_type("ClockRef", json!("reference"));
        reference["target"] = json!(target);
        let mut alias = boundary_type("AliasRef", json!("alias"));
        alias["target"] = json!("ix://acme/orders/ClockRef");
        document["types"]
            .as_array_mut()
            .expect("types")
            .extend([clock, reference, alias]);
        read_package_records(&document).expect("reference control normalizes");
        for inner in ["ix://acme/orders/ClockRef", "ix://acme/orders/AliasRef"] {
            document["types"][2]["inner"] = json!(inner);
            let records =
                read_package_records(&document).expect("Option<Reference<Clock>> normalizes");
            assert!(records
                .iter()
                .any(|record| matches!(record, DomainPackageRecord::OptionType(_))));
        }
        for inner in ["ix://filament/native/Clock", "ix://acme/orders/ClockAlias"] {
            document["types"][2]["inner"] = json!(inner);
            let refusal = package_input([document.to_string().as_bytes()])
                .expect_err("bare clocks remain refused");
            assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
            assert!(
                refusal.detail.contains("INVALID_OPTION_INNER"),
                "{refusal:?}"
            );
        }
    }
}

#[trace("FSpec-FR-154-AC-40")]
#[test]
fn model_intake_boundary_refuses_double_optional_record_fields_through_aliases() {
    for reference in ["ix://acme/orders/OptInt", "ix://acme/orders/AliasOpt"] {
        let mut document = option_boundary_document();
        document["constructs"][0]["construct"]["meaning"] =
            json!("filament.meaning.model.record-value-type/v1");
        document["constructs"][0]["construct"]["members"] = json!({"identityFields":"optional"});
        document["types"][0]["fields"][0]["typeRef"] = json!(reference);
        read_package_records(&document).expect("record required Option control normalizes");
        document["types"][0]["fields"][0]["presence"] = json!("optional");
        let result = read_package_records(&document).expect_err("record double Option refuses");
        assert_eq!(result.len(), 1, "{result:?}");
        assert_eq!(result[0].code, Code::InvalidModelBinding, "{result:?}");
        assert!(
            matches!(&result[0].cause,ModelRefusalCause::IntakeMalformedDeclaration{node,member,..}
            if node=="ix://acme/orders/Widget/code" && member.to_string() == "TypeDefinition.fields[0].presence"),
            "{result:?}"
        );
    }
}

#[trace("FR-1040-AC-8", "FSpec-FR-154-AC-53")]
#[test]
fn model_intake_boundary_keeps_clock_reference_reader_diagnostic() {
    let mut document = boundary_document();
    parse_document(document.to_string().as_bytes(), IntakeLimits::default())
        .expect("valid reader setup");
    document["types"][0]["fields"][0]["typeRef"] = json!("ix://filament/native/ClockReference");
    let refusal =
        package_input([document.to_string().as_bytes()]).expect_err("no pseudo native name");
    assert_eq!(refusal.code, Code::InvalidModelBinding);
    assert!(
        refusal
            .detail
            .contains("agent-ix.semantic-ir.UNRESOLVED_TYPE_REF"),
        "{refusal:?}"
    );
    assert!(
        matches!(&refusal.cause, ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
        if node == "ix://acme/orders/Widget/code" && member.to_string() == "TypeDefinition.fields[0].typeRef")
    );
}

#[trace("FR-260-AC-2")]
#[test]
fn invalid_json_escape_is_refused_at_the_adapter_boundary() {
    let bytes = br#"{"package":{"identity":"test/escape"},"name":"\udc00"}"#;
    let refusal = parse_document(bytes, IntakeLimits::default())
        .expect_err("an isolated surrogate is not a JSON string value");

    assert_eq!(refusal.code, Code::InvalidModelBinding);
    assert!(matches!(
        &refusal.cause,
        ModelRefusalCause::MalformedDeclaration
    ));
    assert!(
        refusal.detail.contains("byte 52"),
        "the parser byte location is retained: {}",
        refusal.detail
    );
}

#[trace("FR-056-AC-1")]
#[test]
fn fcd_validation_refusal_does_not_create_a_core_package_input() {
    let result = package_input([br#"{"package":{"identity":"test/incomplete"}}"#.as_slice()]);

    assert!(result.is_err(), "FCD rejects the incomplete IR document");
}

#[trace("FR-056-AC-19", "FR-260-AC-6")]
#[test]
fn byte_intake_retains_every_fcd_validation_diagnostic() {
    let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .expect("the authored model fixture is JSON");
    document["types"][0]["unrecognizedTypeMember"] = serde_json::json!(true);
    document["types"][1]["anotherUnrecognizedTypeMember"] = serde_json::json!(true);
    let bytes = document.to_string();

    let refusal = parse_document(bytes.as_bytes(), IntakeLimits::default())
        .expect_err("FCD refuses both unknown schema members");

    assert_eq!(refusal.code, Code::InvalidModelBinding);
    assert!(
        matches!(
            &refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if node == "ix://acme/orders/Widget"
                    && member.to_string() == "TypeDefinition"
        ),
        "{refusal:?}"
    );
    assert_eq!(
        refusal
            .detail
            .matches("agent-ix.semantic-ir.SCHEMA_VIOLATION")
            .count(),
        2,
        "the adapter keeps both FCD diagnostics: {}",
        refusal.detail
    );
    assert_eq!(
        refusal
            .detail
            .matches("[invalid_model_binding / malformed-declaration]")
            .count(),
        2,
        "each retained diagnostic keeps its FR-154 mapping: {}",
        refusal.detail
    );
    assert!(refusal.detail.contains("unrecognizedTypeMember"));
    assert!(refusal.detail.contains("anotherUnrecognizedTypeMember"));
}

#[trace("FR-260-AC-2", "FR-260-AC-6", "TC-730")]
#[test]
fn deep_fcd_member_is_rejected_at_the_adapter_boundary() {
    const DEPTH: usize = 100_000;
    let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .expect("the authored model fixture is JSON");
    document["types"][0]["bogus"] = serde_json::json!("@@DEEP@@");
    let text = document.to_string().replace(
        "\"@@DEEP@@\"",
        &format!("{}0{}", "[".repeat(DEPTH), "]".repeat(DEPTH)),
    );
    let refusal = parse_document(
        text.as_bytes(),
        IntakeLimits {
            input_bytes: u64::MAX,
            sequence_maximum: u32::MAX,
        },
    )
    .expect_err("the FCD schema rejects an unknown deeply nested type member");

    assert_eq!(refusal.code, Code::InvalidModelBinding);
    assert!(
        matches!(
            &refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { .. }
        ),
        "refusal: {refusal:?}"
    );
    assert!(refusal.detail.contains("FCD validation refused package"));
}

#[trace("FR-260-AC-6", "TC-730")]
#[test]
fn byte_validation_refusal_retains_all_fcd_diagnostics_and_fr154_cause() {
    let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .expect("the authored model fixture is JSON");
    document["types"][0]["unknownPolicy"] = serde_json::json!("unexpected");
    document["types"][0]["fields"][0]["multiplicity"]["upper"] = serde_json::json!(-1);
    document["types"][0]["origin"] = serde_json::json!({
        "source": {
            "sourceIdentity": "ix://acme/orders/spec",
            "path": "Widget.md",
            "startLine": 3,
            "startColumn": 5
        }
    });
    let bytes = serde_json::to_vec(&document).expect("the mutated document is JSON");
    let refusal = parse_document(&bytes, IntakeLimits::default())
        .expect_err("FCD reports both malformed members");

    assert_eq!(refusal.code, Code::InvalidModelBinding);
    assert!(
        matches!(
            &refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration {
                node,
                artifact: Some(artifact),
                span: Some(span),
                member,
        } if node == "ix://acme/orders/Widget/code"
                && artifact == "ix://acme/orders/spec"
                && (span.start.line.get(), span.start.column.get()) == (3, 5)
            && member.to_string().contains("multiplicity")
        ),
        "refusal: {refusal:?}"
    );
    assert!(
        refusal.detail.contains("unknownPolicy"),
        "{}",
        refusal.detail
    );
    assert!(
        refusal.detail.contains("multiplicity/upper"),
        "{}",
        refusal.detail
    );
}

/// The shared validator admits exact Rational value types and refuses keywords
/// outside both vocabularies.
#[trace("FR-505-AC-1")]
#[test]
fn rational_value_types_pass_the_adapter_and_other_keywords_do_not() {
    package_input([HANDOFF_FIXTURE.as_bytes()]).expect("the Rational value types are admitted");
    let foreign = HANDOFF_FIXTURE.replace(
        "\"keyword\": \"maxDenominator\"",
        "\"keyword\": \"maxQuotient\"",
    );
    assert_ne!(
        foreign, HANDOFF_FIXTURE,
        "the fixture holds the edited keyword"
    );
    let refusal = package_input([foreign.as_bytes()]).expect_err("an unknown keyword");
    assert_eq!(refusal.code, Code::InvalidModelBinding);
    assert!(refusal.detail.contains("maxQuotient"), "{}", refusal.detail);
}

/// The shared validator checks the entire constraint envelope.
#[trace("FR-505-AC-1")]
#[test]
fn a_rational_value_type_keeps_every_other_refusal() {
    let refused = |from: &str, to: &str| {
        let edited = HANDOFF_FIXTURE.replacen(from, to, 1);
        assert_ne!(edited, HANDOFF_FIXTURE, "the fixture holds {from}");
        package_input([edited.as_bytes()]).expect_err(to)
    };

    let code = "\"diagnosticCode\": \"bound.maxDenominator\"";
    for to in [
        "\"diagnosticCode\": \"\"".to_owned(),
        format!("{code}, \"surplus\": 1"),
        "\"surplus\": 1".to_owned(),
    ] {
        let refusal = refused(code, &to);
        assert_eq!(refusal.code, Code::InvalidModelBinding, "{to}");
    }
}

fn handoff_with_ratio_bounds(change: impl FnOnce(&mut Vec<Value>)) -> Value {
    let mut document: Value = serde_json::from_str(HANDOFF_FIXTURE).expect("checked handoff JSON");
    let ratio = document["types"]
        .as_array_mut()
        .expect("model types")
        .iter_mut()
        .find(|definition| definition["identity"] == RATIO)
        .expect("fixture declares Ratio");
    change(ratio["constraints"].as_array_mut().expect("Ratio bounds"));
    document
}

fn read_handoff_records(document: &Value) -> Result<Vec<DomainPackageRecord>, Vec<ModelRefusal>> {
    let bytes = document.to_string();
    let admitted = parse_document(bytes.as_bytes(), IntakeLimits::default())
        .map_err(|refusal| vec![refusal])?;
    read_records(HANDOFF_PACKAGE, &admitted)
}

#[trace("FR-505-AC-1", "FR-505-AC-3", "TC-1300")]
#[test]
fn rational_bounds_are_exact_at_the_byte_intake_boundary() {
    for (lower, upper, expected_lower, expected_upper) in [
        (
            json!(-9_007_199_254_740_992_i64),
            json!(9_007_199_254_740_992_i64),
            -9_007_199_254_740_992_i64,
            9_007_199_254_740_992_i64,
        ),
        (
            json!("-9223372036854775808"),
            json!("9223372036854775807"),
            i64::MIN,
            i64::MAX,
        ),
    ] {
        let document = handoff_with_ratio_bounds(|bounds| {
            bounds[0]["operands"]["value"] = lower;
            bounds[1]["operands"]["value"] = upper;
        });
        let records = read_handoff_records(&document).expect("exact bounds are admitted");
        let domain = records
            .iter()
            .find_map(|record| match record {
                DomainPackageRecord::ScalarType(scalar) if scalar.key.node == RATIO => {
                    match &scalar.domain {
                        ScalarValueDomain::Rational {
                            domain: Some(domain),
                            ..
                        } => Some(domain),
                        _ => None,
                    }
                }
                _ => None,
            })
            .expect("bounded Ratio record");
        assert_eq!(domain.numerator().lower(), &Integer::from(expected_lower));
        assert_eq!(domain.numerator().upper(), &Integer::from(expected_upper));
    }
    for input in [-9_007_199_254_740_993_i64, 9_007_199_254_740_993_i64] {
        let document = handoff_with_ratio_bounds(|bounds| {
            bounds[usize::from(input.is_positive())]["operands"]["value"] = json!(input);
        });
        let refusals = read_handoff_records(&document).expect_err("integer outside exact limit");
        let [refusal] = refusals.as_slice() else {
            panic!("expected one number refusal: {refusals:?}");
        };
        assert_eq!(refusal.code, Code::NoncanonicalWire);
        assert!(matches!(
            &refusal.cause,
            ModelRefusalCause::NoncanonicalNumber { .. }
        ));
    }
}

#[trace("FR-505-AC-2", "FR-505-AC-3", "FR-505-AC-8", "TC-1300")]
#[test]
fn rational_defects_keep_their_first_refusal_through_byte_intake() {
    let check = |document: Value, code, member_suffix: &str, detail: &str| {
        let refusals = read_handoff_records(&document).expect_err("Rational value type refuses");
        let [refusal] = refusals.as_slice() else {
            panic!("expected one Rational refusal: {refusals:?}");
        };
        assert_eq!(refusal.code, code, "{refusal:?}");
        let member = match &refusal.cause {
            ModelRefusalCause::IntakeMalformedDeclaration { member, .. }
            | ModelRefusalCause::UnsupportedDeclarationForm { member, .. } => member,
            cause => panic!("expected the Rational checker refusal: {cause:?}"),
        };
        assert!(member.to_string().ends_with(member_suffix), "{refusal:?}");
        assert!(refusal.detail.contains(detail), "{refusal:?}");
    };
    check(
        handoff_with_ratio_bounds(|bounds| {
            bounds[0]["operands"] = json!(null);
            bounds.remove(2);
        }),
        Code::InvalidModelBinding,
        "constraints",
        "minDenominator: missing",
    );
    check(
        handoff_with_ratio_bounds(|bounds| {
            bounds[0]["keyword"] = json!("minLength");
            bounds[0]["operands"] = json!({ "value": 1 });
            bounds[0]["appliesTo"] = json!("ix://agent-ix/checked-handoff/Absent");
            bounds.push(bounds[1].clone());
        }),
        Code::UnsupportedConstruct,
        ".keyword",
        "minLength",
    );
    check(
        handoff_with_ratio_bounds(|bounds| {
            bounds.remove(2);
            bounds.push(bounds[1].clone());
        }),
        Code::InvalidModelBinding,
        ".keyword",
        "\"maxNumerator\" is declared twice",
    );
}

#[trace("FR-056-AC-19", "FR-505-AC-2", "TC-1300")]
#[test]
fn rational_duplicate_bounds_report_each_declaration_in_source_order() {
    let mut document = handoff_with_ratio_bounds(|bounds| bounds.push(bounds[1].clone()));
    let types = document["types"].as_array_mut().expect("model types");
    let ratio_index = types
        .iter()
        .position(|definition| definition["identity"] == RATIO)
        .expect("fixture declares Ratio");
    let ratio = types.remove(ratio_index);
    types.insert(2, ratio);
    let exact = types
        .iter_mut()
        .find(|definition| definition["identity"] == "ix://agent-ix/checked-handoff/Exact")
        .expect("fixture declares Exact");
    let exact_bounds = exact["constraints"].as_array_mut().expect("Exact bounds");
    exact_bounds.push(exact_bounds[2].clone());

    let refusals =
        parse_document_with_causes(document.to_string().as_bytes(), IntakeLimits::default())
            .expect_err("both Rational declarations refuse");
    let refusals: Vec<_> = refusals.iter().collect();
    let [ratio, exact] = refusals.as_slice() else {
        panic!("expected one refusal per declaration: {refusals:?}");
    };
    for (refusal, location, keyword) in [
        (ratio, "$.types[2].constraints[4]:", "maxNumerator"),
        (exact, "$.types[11].constraints[4]:", "minDenominator"),
    ] {
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert!(
            matches!(
                &refusal.cause,
                ModelRefusalCause::IntakeMalformedDeclaration { member, .. }
                    if member.to_string() == "TypeDefinition.constraints[4].keyword"
            ),
            "{refusal:?}"
        );
        assert!(
            refusal.detail.starts_with(location)
                && refusal
                    .detail
                    .contains(&format!("\"{keyword}\" is declared twice")),
            "{refusal:?}"
        );
    }
}

#[trace("FR-056-AC-19", "FR-505-AC-2", "TC-1300")]
#[test]
fn rational_bound_identity_collision_across_types_remains_a_shared_refusal() {
    let other_bound = "ix://agent-ix/checked-handoff/Exact/constraints/maxNumerator";
    let document = handoff_with_ratio_bounds(|bounds| {
        bounds[1]["identity"] = json!(other_bound);
        bounds.push(bounds[1].clone());
    });
    let refusals =
        parse_document_with_causes(document.to_string().as_bytes(), IntakeLimits::default())
            .expect_err("the shared reader refuses both identity collisions");
    assert_eq!(refusals.iter().count(), 2, "{refusals:?}");
    assert!(refusals.iter().all(|refusal| matches!(
        &refusal.cause,
        ModelRefusalCause::ConflictingBinding { key, .. } if key.node == other_bound
    )));
}
