// SPDX-License-Identifier: AGPL-3.0-or-later
//! Domain-package intake refuses an integer with no exact double as
//! `noncanonical_wire`/`inexact-integer`.

use ix_trace_rs::trace;

use fsl_model_intake::package_input;
use fsl_semantics::model::intake::admit;
use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};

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
        let refused = fsl_model_intake::parse_document(raw.as_bytes(), IntakeLimits::default())
            .expect_err("the numeric refusal precedes schema validation");
        assert_eq!(refused.code, Code::NoncanonicalWire, "{raw}: {refused:?}");
        assert!(
            matches!(&refused.cause, ModelRefusalCause::NoncanonicalNumber { inexact, document_pointer }
            if inexact.as_str() == kind && document_pointer.as_str() == pointer),
            "{raw}: {refused:?}"
        );
        assert!(refused.detail.contains(lexeme), "{raw}: {refused:?}");
    }
    let repeated =
        fsl_model_intake::parse_document(br#"{"a":1,"a":2,"n":1e-400}"#, IntakeLimits::default())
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
