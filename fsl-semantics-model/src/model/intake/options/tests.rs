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
