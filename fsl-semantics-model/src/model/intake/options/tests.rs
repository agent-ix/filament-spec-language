// SPDX-License-Identifier: AGPL-3.0-or-later
//! The neutral package route owns Option admission, without an FCD reader.

use super::super::{
    read_domain_package, read_records, tests::option_wire_document, DomainPackageRef,
    ModelPackageDocument, ModelRefusal, ModelRefusalCause,
};
use fsl_foundation::Code;
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn valid_document() -> Value {
    let value = option_wire_document(Some(json!("ix://filament/native/Integer")));
    let document = ModelPackageDocument::from_value(value.clone());
    read_records("acme/optionals", &document).expect("valid neutral Option setup");
    let package = read_domain_package(selection(), &document).expect("valid neutral package setup");
    assert!(package.intake_refusals.is_empty(), "{package:?}");
    value
}

fn selection() -> DomainPackageRef {
    DomainPackageRef {
        identity: "acme/optionals".to_owned(),
    }
}

fn refusals(value: Value) -> Vec<ModelRefusal> {
    let document = ModelPackageDocument::from_value(value);
    let records = read_records("acme/optionals", &document).expect_err("neutral refusal");
    let package = match read_domain_package(selection(), &document) {
        Ok(package) => package.intake_refusals,
        Err(refusals) => refusals,
    };
    assert_eq!(
        records, package,
        "both neutral callers retain the same refusal order"
    );
    package
}

fn assert_malformed(refusal: &ModelRefusal, identity: &str, path: &str) {
    assert_eq!(refusal.code, Code::InvalidModelBinding, "{refusal:?}");
    assert!(
        matches!(&refusal.cause,
        ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
            if node == identity && member.to_string() == path),
        "{refusal:?}"
    );
}

fn constraint(subject: &str) -> Value {
    json!({"identity":"ix://acme/optionals/Holder/constraints/min",
        "keyword":"min", "operands":{"value":"0"}, "appliesTo":subject,
        "diagnosticCode":"bound.min", "origin":{"generated":{
            "generatorIdentity":"ix://acme/optionals/Holder", "generatorVersion":"1.0.0",
            "inputIdentities":["ix://acme/optionals/Holder"]}}})
}

fn assert_valid(value: &Value) {
    let document = ModelPackageDocument::from_value(value.clone());
    read_records("acme/optionals", &document).expect("valid neutral control");
    let package = read_domain_package(selection(), &document).expect("valid package control");
    assert!(package.intake_refusals.is_empty(), "{package:?}");
}

#[trace("FSpec-FR-154-AC-53", "FSpec-FR-154-AC-39", "FSpec-FR-154-AC-40")]
#[test]
fn clock_references_are_option_values_through_aliases() {
    for target in [
        "ix://filament/native/Clock",
        "ix://acme/optionals/ClockAlias",
    ] {
        let mut document = valid_document();
        let mut clock = document["types"][2].clone();
        clock["identity"] = json!("ix://acme/optionals/ClockAlias");
        clock["target"] = json!("ix://filament/native/Clock");
        let mut reference = clock.clone();
        reference["identity"] = json!("ix://acme/optionals/RefOpt");
        reference["kind"] = json!("reference");
        reference["target"] = json!(target);
        let mut alias = clock.clone();
        alias["identity"] = json!("ix://acme/optionals/AliasRef");
        alias["target"] = json!("ix://acme/optionals/RefOpt");
        document["types"]
            .as_array_mut()
            .expect("types")
            .extend([clock, reference, alias]);
        assert_valid(&document);
        for inner in ["ix://acme/optionals/RefOpt", "ix://acme/optionals/AliasRef"] {
            document["types"][0]["inner"] = json!(inner);
            assert_valid(&document);
        }
        for inner in [
            "ix://filament/native/Clock",
            "ix://acme/optionals/ClockAlias",
        ] {
            document["types"][0]["inner"] = json!(inner);
            let result = refusals(document.clone());
            assert_eq!(result.len(), 1, "{result:?}");
            assert_malformed(
                &result[0],
                "ix://acme/optionals/OptInt",
                "TypeDefinition.inner",
            );
        }
    }
}

#[trace("FSpec-FR-154-AC-40", "FR-056-AC-65")]
#[test]
fn record_dispatch_checks_option_field_presence_and_keeps_binder_errors() {
    for reference in ["ix://acme/optionals/OptInt", "ix://acme/optionals/AliasOpt"] {
        let mut document = valid_document();
        document["constructs"][0]["construct"]["meaning"] =
            json!("filament.meaning.model.record-value-type/v1");
        document["types"][1]["operations"] = json!([]);
        document["types"][1]["fields"][0]["typeRef"] = json!(reference);
        assert_valid(&document);
        let mut invalid = document.clone();
        invalid["types"][1]["fields"][0]["presence"] = json!("optional");
        let result = refusals(invalid.clone());
        assert_eq!(result.len(), 1, "{result:?}");
        assert_malformed(&result[0], "ix://acme/optionals/Holder/a", "Field.presence");
        invalid["types"][1]["fields"][0]["typeRef"] = json!("invalid");
        let result = refusals(invalid);
        assert_eq!(result.len(), 1, "{result:?}");
        assert!(
            matches!(&result[0].cause, ModelRefusalCause::IntakeMalformedDeclaration { member, .. }
            if member.to_string().ends_with("typeRef")),
            "{result:?}"
        );
    }
}

fn parameter_document(reference: &str) -> Value {
    let mut document = valid_document();
    let operation = &mut document["types"][1]["operations"][0];
    let mut parameter = operation["params"][0].clone();
    parameter["identity"] = json!("ix://acme/optionals/Holder/read/second");
    parameter["name"] = json!("second");
    parameter["typeRef"] = json!(reference);
    operation["params"]
        .as_array_mut()
        .expect("params")
        .push(parameter);
    operation["origin"] = json!({"source":{"sourceIdentity":"ix://acme/optionals/operation-source", "path":"operation.native",
        "startLine":11,"startColumn":4,"endLine":12,"endColumn":5}});
    assert_valid(&document);
    document
}

fn assert_parameter_origin(refusal: &ModelRefusal) {
    assert_malformed(
        refusal,
        "ix://acme/optionals/Holder/read",
        "Operation.params[1].presence",
    );
    assert!(
        matches!(&refusal.cause,
        ModelRefusalCause::IntakeMalformedDeclaration { artifact:Some(artifact), span:Some(span), .. }
            if artifact == "ix://acme/optionals/operation-source"
                && span.start.line == 11 && span.start.column == 4),
        "{refusal:?}"
    );
}

#[trace("FR-056-AC-65", "FSpec-FR-154-AC-40")]
#[test]
fn parameter_presence_uses_operation_owner_origin_and_relative_path() {
    for reference in ["ix://acme/optionals/OptInt", "ix://acme/optionals/AliasOpt"] {
        let valid = parameter_document(reference);
        for presence in [
            None,
            Some(Value::Null),
            Some(json!("maybe")),
            Some(json!("optional")),
        ] {
            let mut document = valid.clone();
            let parameter = document["types"][1]["operations"][0]["params"][1]
                .as_object_mut()
                .expect("parameter");
            parameter.remove("presence");
            if let Some(value) = presence {
                parameter.insert("presence".to_owned(), value);
            }
            let result = refusals(document);
            assert_eq!(result.len(), 1, "{result:?}");
            assert_parameter_origin(&result[0]);
        }
    }
}

#[trace("FSpec-FR-154-AC-3", "FSpec-FR-154-AC-40", "FR-056-AC-65")]
#[test]
fn independent_field_and_parameter_failures_are_both_retained_in_node_order() {
    let mut document = parameter_document("ix://acme/optionals/AliasOpt");
    document["types"][1]["fields"][0]["presence"] = json!("optional");
    document["types"][1]["operations"][0]["params"][1]["presence"] = json!("optional");
    let result = refusals(document);
    assert_eq!(result.len(), 2, "{result:?}");
    assert_malformed(&result[0], "ix://acme/optionals/Holder/a", "Field.presence");
    assert_parameter_origin(&result[1]);
}

#[trace("FSpec-FR-154-AC-41")]
#[test]
fn forbidden_members_refuse_once_at_the_option_without_user_cascades() {
    let valid = valid_document();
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
            json!([constraint("ix://filament/native/Integer")]),
        ),
    ] {
        let mut value_document = valid.clone();
        value_document["types"][0][member] = value;
        value_document["types"][1]["fields"][0]["typeRef"] = json!("ix://acme/optionals/AliasOpt");
        value_document["types"][1]["fields"][0]["presence"] = json!("optional");
        value_document["types"][1]["operations"][0]["params"][0]["presence"] = json!("optional");
        let result = refusals(value_document);
        assert_eq!(result.len(), 1, "{member}: {result:?}");
        assert_malformed(
            &result[0],
            "ix://acme/optionals/OptInt",
            &format!("TypeDefinition.{member}"),
        );
    }
}

#[trace("FSpec-FR-154-AC-41")]
#[test]
fn option_refusals_keep_shape_constraint_inner_order() {
    for members in [
        [("fields", json!([])), ("bound", json!({"lower":0}))],
        [("bound", json!({"lower":0})), ("fields", json!([]))],
    ] {
        let mut document = valid_document();
        for (member, value) in members {
            document["types"][0][member] = value;
        }
        document["types"][0]["target"] = json!("ix://acme/optionals/Absent");
        document["types"][0]["constraints"] = json!([constraint("ix://filament/native/Integer")]);
        document["types"][0]["inner"] = Value::Null;
        let result = refusals(document);
        assert_eq!(result.len(), 5, "{result:?}");
        for (refusal, member) in
            result
                .iter()
                .zip(["bound", "fields", "target", "constraints", "inner"])
        {
            assert_malformed(
                refusal,
                "ix://acme/optionals/OptInt",
                &format!("TypeDefinition.{member}"),
            );
        }
    }
}

#[trace("FSpec-FR-154-AC-40", "FSpec-FR-154-AC-41")]
#[test]
fn constraints_and_references_cannot_target_options_through_aliases() {
    let valid = valid_document();
    for subject in ["ix://acme/optionals/OptInt", "ix://acme/optionals/AliasOpt"] {
        let mut document = valid.clone();
        document["types"][1]["constraints"] = json!([constraint(subject)]);
        let result = refusals(document);
        assert_eq!(result.len(), 1, "{result:?}");
        assert_malformed(
            &result[0],
            "ix://acme/optionals/Holder",
            "TypeDefinition.constraints[0].appliesTo",
        );

        let mut document = valid.clone();
        let mut reference = document["types"][2].clone();
        reference["identity"] = json!("ix://acme/optionals/RefOpt");
        reference["kind"] = json!("reference");
        reference["target"] = json!("ix://filament/native/Clock");
        document["types"]
            .as_array_mut()
            .expect("types")
            .push(reference);
        let neutral = ModelPackageDocument::from_value(document.clone());
        let package = read_domain_package(selection(), &neutral).expect("valid reference control");
        assert!(package.intake_refusals.is_empty(), "{package:?}");
        document["types"][5]["target"] = json!(subject);
        let result = refusals(document);
        assert_eq!(result.len(), 1, "{result:?}");
        assert_malformed(
            &result[0],
            "ix://acme/optionals/RefOpt",
            "TypeDefinition.target",
        );
    }
}
