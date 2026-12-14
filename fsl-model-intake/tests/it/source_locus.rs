// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reader diagnostics preserve source identity without inventing byte authority.

use fsl_foundation::Code;
use fsl_model_intake::{parse_document, IntakeLimits, ModelRefusalCause};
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
    assert!(span.is_none(), "line/column supplies no artifact byte span");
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
}
