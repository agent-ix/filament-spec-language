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
                && (span.start.line, span.start.column) == (3, 5)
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

/// The shared validator's vocabulary has no exact Rational value type; intake
/// sets aside only the members FSL adds, and still refuses any other keyword.
#[trace("FR-505-AC-1")]
#[test]
fn rational_value_types_pass_the_adapter_and_other_keywords_do_not() {
    let bytes = include_bytes!("../../../examples/checked-handoff/model.semantic-ir.json");
    package_input([bytes.as_slice()]).expect("the Rational value types are admitted");

    let text = std::str::from_utf8(bytes).expect("the fixture is UTF-8");
    let foreign = text.replace(
        "\"keyword\": \"maxDenominator\"",
        "\"keyword\": \"maxQuotient\"",
    );
    assert_ne!(foreign, text, "the fixture holds the edited keyword");
    let refusal = package_input([foreign.as_bytes()]).expect_err("an unknown keyword");
    assert_eq!(refusal.code, Code::InvalidModelBinding);
    assert!(refusal.detail.contains("maxQuotient"), "{}", refusal.detail);
}

/// Setting aside the Rational members leaves every other finding in place: the
/// shared validator still checks a bound constraint's own members, and the
/// Rational reader refuses a malformed `unit` or operand.
#[trace("FR-505-AC-3", "FR-505-AC-7")]
#[test]
fn a_rational_value_type_keeps_every_other_refusal() {
    let text = include_str!("../../../examples/checked-handoff/model.semantic-ir.json");
    let refused = |from: &str, to: &str| {
        let edited = text.replacen(from, to, 1);
        assert_ne!(edited, text, "the fixture holds {from}");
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

    let unit = refused(
        "\"scalar\": \"rational\",",
        "\"scalar\": \"rational\", \"unit\": 1,",
    );
    assert!(unit.detail.contains("ix://filament/unit/"), "{}", unit.detail);

    let operand = refused("\"value\": 2\n", "\"value\": 1.5\n");
    assert!(operand.detail.contains("maxDenominator"), "{}", operand.detail);
}
