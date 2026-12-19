// SPDX-License-Identifier: AGPL-3.0-or-later
//! Domain-package intake refuses an integer with no exact double as
//! `noncanonical_wire`/`inexact-integer`.

use ix_trace_rs::trace;

use fsl_model_intake::ReadFailure;
use fsl_semantics::model::intake::admit;
use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};

fn limits() -> (filament_exact::Bounds, filament_exact::StorageBudget) {
    let values = filament_exact::ValueLimits {
        integer_bits: 1 << 16,
        decimal_digits: 1 << 16,
        scale_expansion: 1 << 16,
        text_input_bytes: 1 << 16,
        text_scalars: 1 << 16,
        normalized_scalars: 1 << 16,
        unit_edges: 1 << 16,
        value_occurrences: 1 << 16,
    };
    (
        filament_exact::Bounds::new(values, filament_exact::Cancel::new()),
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 1 << 34),
    )
}

/// The intake refusal; a stop under these generous limits is a test failure.
fn unstopped<T>(result: Result<T, ReadFailure<ModelRefusal>>) -> Result<T, ModelRefusal> {
    result.map_err(|failure| match failure {
        ReadFailure::Refused(refusal) => refusal,
        ReadFailure::Stopped(stop) => panic!("the generous limits stopped intake: {stop:?}"),
    })
}

fn parse_document(
    bytes: &[u8],
    limits_: fsl_foundation::IntakeLimits,
) -> Result<fsl_semantics::model::intake::ModelPackageDocument, ModelRefusal> {
    let (bounds, storage) = limits();
    unstopped(fsl_model_intake::parse_document(
        bytes, limits_, &bounds, &storage,
    ))
}

fn package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<fsl_semantics::model::intake::ModelPackageInput, ModelRefusal> {
    let (bounds, storage) = limits();
    unstopped(fsl_model_intake::package_input(
        documents, &bounds, &storage,
    ))
}

/// Producer validation keeps the actual first erroneous member and its source
/// origin, while retaining every validation diagnostic in the detail.
#[trace("FR-260-AC-6")]
#[test]
fn producer_validation_preserves_the_first_member_origin_and_all_diagnostics() {
    use fsl_foundation::IntakeLimits;
    use serde_json::json;

    let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .expect("the existing authored fixture is JSON");
    let field = &mut document["types"][0]["fields"][0];
    field["origin"] = json!({"source": {
        "sourceIdentity": "ix://acme/orders/spec", "path": "orders.fspec",
        "startLine": 23, "startColumn": 7
    }});
    parse_document(
        &serde_json::to_vec(&document).unwrap(),
        IntakeLimits::default(),
    )
    .expect("the actual producer accepts the located base before mutation");
    document["types"][0]["fields"][0]["multiplicity"]["lower"] = json!(-1);
    document["types"][0]["fields"][0]["multiplicity"]["upper"] = json!(-1);
    let refused = parse_document(
        &serde_json::to_vec(&document).unwrap(),
        IntakeLimits::default(),
    )
    .expect_err("invalid multiplicities refuse at the outer adapter");
    assert_eq!(refused.code.as_str(), "invalid_model_binding");
    let ModelRefusalCause::IntakeMalformedDeclaration {
        node,
        artifact,
        span,
        member,
    } = &refused.cause
    else {
        panic!("the producer must preserve its typed location: {refused:?}");
    };
    assert_eq!(node, "ix://acme/orders/Widget/code");
    assert_eq!(artifact.as_deref(), Some("ix://acme/orders/spec"));
    let span = span.as_ref().expect("the actual source locus is retained");
    assert_eq!((span.start.line.get(), span.start.column.get()), (23, 7));
    assert_eq!(
        member.to_string(),
        "TypeDefinition.fields[0].multiplicity.lower"
    );
    assert!(
        refused
            .detail
            .contains("/ir/types/0/fields/0/multiplicity/lower"),
        "{refused:?}"
    );
    assert!(
        refused
            .detail
            .contains("/ir/types/0/fields/0/multiplicity/upper"),
        "{refused:?}"
    );
}

/// Admit `raw`: refused with the refusal, or `None` when `raw` admits.
fn refusal_of(raw: &str) -> Option<ModelRefusal> {
    let packages = package_input([raw.as_bytes()]).map_err(Some);
    let packages = match packages {
        Ok(packages) => packages,
        Err(refusal) => return refusal,
    };
    admit(
        "test/golden",
        &packages,
        fsl_foundation::IntakeLimits::default(),
    )
    .err()
}

/// `raw` refuses `noncanonical_wire` with cause `inexact-integer` at `/n`.
fn assert_inexact_integer_at_n(raw: &str, what: &str) {
    let refusal = refusal_of(raw).unwrap_or_else(|| panic!("{what} admitted"));
    assert_eq!(
        refusal.code,
        fsl_foundation::diagnostic::Code::NoncanonicalWire,
        "{what}"
    );
    assert!(
        matches!(
            &refusal.cause,
            ModelRefusalCause::NoncanonicalNumber { inexact, document_pointer }
                if inexact.as_str() == "inexact-integer" && document_pointer.as_str() == "/n"
        ),
        "{what}: {:?}",
        refusal.cause
    );
}

fn big_integer_document(literal: &str) -> String {
    format!(r#"{{"package":{{"identity":"test/golden","version":"1"}},"n":{literal}}}"#)
}

/// An integer outside ±2^53 has no exact double, so intake refuses it as
/// `noncanonical_wire`/`inexact-integer`, whatever its spelling.
#[trace("TC-145", "FR-056-AC-13")]
#[test]
fn big_integers_are_refused_as_inexact() {
    for literal in [
        "18446744073709551615",
        "18446744073709551616",
        "123456789012345678901234567890",
        "-9007199254740993",
    ] {
        assert_inexact_integer_at_n(&big_integer_document(literal), literal);
    }
}

#[trace("TC-145", "FR-056-AC-13", "FR-056-AC-14")]
#[test]
fn numeric_refusals_precede_schema_checks_and_preserve_source_order() {
    use fsl_foundation::{Code, IntakeLimits};
    for (raw, kind, pointer, lexeme) in [
        (
            r#"{"b":9007199254740993,"a":[1e20]}"#,
            "inexact-integer",
            "/b",
            "9007199254740993",
        ),
        (
            r#"{"a/b":[{"c~d":1e20}]}"#,
            "inexact-integer",
            "/a~1b/0/c~0d",
            "1e20",
        ),
        (
            r#"{"x":[1e-400,1e400]}"#,
            "inexact-integer",
            "/x/1",
            "1e400",
        ),
        (
            r#"{"a":1,"a":2,"n":1e400}"#,
            "inexact-integer",
            "/n",
            "1e400",
        ),
        ("[1e400", "inexact-integer", "/0", "1e400"),
        (r#"{"n":1e-400}"#, "inexact-number", "/n", "1e-400"),
    ] {
        let refused = parse_document(raw.as_bytes(), IntakeLimits::default())
            .expect_err("the numeric refusal precedes schema validation");
        assert_eq!(refused.code, Code::NoncanonicalWire, "{raw}: {refused:?}");
        assert!(
            matches!(&refused.cause, ModelRefusalCause::NoncanonicalNumber { inexact, document_pointer }
            if inexact.as_str() == kind && document_pointer.as_str() == pointer),
            "{raw}: {refused:?}"
        );
        assert!(refused.detail.contains(lexeme), "{raw}: {refused:?}");
    }
    let repeated = parse_document(br#"{"a":1,"a":2,"n":1e-400}"#, IntakeLimits::default())
        .expect_err("a duplicate member is the reader fault before an underflow");
    assert_eq!(repeated.code, Code::InvalidModelBinding);
}

#[trace("TC-145", "FR-056-AC-13", "FR-056-AC-14")]
#[test]
fn exact_number_lexemes_share_the_observation_numeric_policy() {
    use fsl_semantics::model::intake::number_lexeme_inexactness;
    for lexeme in [
        "0.1",
        "1.0",
        "-0",
        "5e-324",
        "9007199254740992",
        "-9007199254740992",
    ] {
        assert_eq!(number_lexeme_inexactness(lexeme), None, "{lexeme}");
    }
    for (lexeme, expected) in [
        ("9007199254740993", "inexact-integer"),
        ("1e400", "inexact-integer"),
        ("1e-400", "inexact-number"),
        ("0.1000000000000000000001", "inexact-number"),
    ] {
        assert_eq!(
            number_lexeme_inexactness(lexeme).map(|cause| cause.as_str()),
            Some(expected),
            "{lexeme}"
        );
    }
}
