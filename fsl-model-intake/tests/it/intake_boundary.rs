// SPDX-License-Identifier: AGPL-3.0-or-later
//! FCD parsing and validation stay at the model-intake adapter boundary.

use fsl_foundation::Code;
use fsl_model_intake::{package_input, parse_document, IntakeLimits};
use fsl_semantics::model::normalize::ModelRefusalCause;
use ix_trace_rs::trace;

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

#[trace("FR-260-AC-2", "TC-730")]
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
    assert!(matches!(
        &refusal.cause,
        ModelRefusalCause::MalformedDeclaration
    ));
    assert!(refusal.detail.contains("FCD validation refused package"));
}
