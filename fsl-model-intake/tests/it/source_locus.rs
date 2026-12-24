// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reader diagnostics preserve source identity without inventing byte authority.

use crate::bounded::parse_document;
use fsl_foundation::Code;
use fsl_model_intake::{IntakeLimits, ModelRefusalCause};
use ix_trace_rs::trace;
use serde_json::{json, Value};

#[test]
#[trace("FR-056-AC-33", "FR-105-AC-21")]
fn source_locus_diagnostic_never_invents_original_artifact_byte_zero() {
    let mut document: Value = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .unwrap();
    let node = document["types"][0]["identity"]
        .as_str()
        .unwrap()
        .to_owned();
    document["types"][0]["origin"] = json!({"source": {
        "sourceIdentity": "ix://acme/orders/spec", "path": "orders.fspec",
        "startLine": 47, "startColumn": 9
    }});
    parse_document(document.to_string().as_bytes(), IntakeLimits::default())
        .expect("the complete fixture admits with genuine line/column metadata and no bytes");

    document["types"][0]["unrecognizedTypeMember"] = json!(true);
    let refusal = parse_document(document.to_string().as_bytes(), IntakeLimits::default())
        .expect_err("only the unknown member is malformed");
    assert_eq!(refusal.code, Code::InvalidModelBinding);
    assert_eq!(refusal.cause.as_str(), "malformed-declaration");
    let ModelRefusalCause::IntakeMalformedDeclaration {
        node: actual,
        artifact,
        span,
        member,
    } = &refusal.cause
    else {
        panic!("the real reader diagnostic retains its owning declaration: {refusal:?}");
    };
    assert_eq!(actual, &node);
    assert_eq!(member.to_string(), "TypeDefinition");
    assert_eq!(artifact.as_deref(), Some("ix://acme/orders/spec"));
    let coordinates = span.expect("the reader returns the real source coordinates");
    assert_eq!(coordinates.start.line.get(), 47);
    assert_eq!(coordinates.start.column.get(), 9);
    assert_eq!(coordinates.end, coordinates.start);
    assert!(refusal
        .detail
        .contains("agent-ix.semantic-ir.SCHEMA_VIOLATION"));
    assert!(
        refusal.detail.contains(&format!(
            "agent-ix.semantic-ir.SCHEMA_VIOLATION at /ir/types/0 (owner {node})"
        )),
        "the reader locates an unknown property at its containing object: {}",
        refusal.detail
    );
    for (line, column) in [(53_u64, 9_u64), (47, 11)] {
        document["types"][0]["origin"]["source"]["startLine"] = json!(line);
        document["types"][0]["origin"]["source"]["startColumn"] = json!(column);
        let changed =
            parse_document(document.to_string().as_bytes(), IntakeLimits::default()).unwrap_err();
        let ModelRefusalCause::IntakeMalformedDeclaration {
            span: Some(position),
            ..
        } = &changed.cause
        else {
            panic!("changed source coordinates are retained: {changed:?}");
        };
        assert_eq!(
            (position.start.line.get(), position.start.column.get()),
            (line, column)
        );
        assert_ne!(changed.cause, refusal.cause);
    }
}

#[test]
#[trace("FR-056-AC-33", "FR-105-AC-21")]
fn source_locus_generated_reader_origin_has_no_artifact_or_coordinates() {
    let mut document: Value = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .unwrap();
    assert!(document["types"][0]["origin"].get("generated").is_some());
    parse_document(document.to_string().as_bytes(), IntakeLimits::default()).unwrap();
    document["types"][0]["unrecognizedTypeMember"] = json!(true);
    let refusal =
        parse_document(document.to_string().as_bytes(), IntakeLimits::default()).unwrap_err();
    assert_eq!(refusal.code, Code::InvalidModelBinding);
    let ModelRefusalCause::IntakeMalformedDeclaration {
        artifact,
        span,
        member,
        ..
    } = &refusal.cause
    else {
        panic!("the same malformed member refuses: {refusal:?}");
    };
    assert_eq!(member.to_string(), "TypeDefinition");
    assert!(artifact.is_none());
    assert!(span.is_none());
}
