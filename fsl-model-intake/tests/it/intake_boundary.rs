// SPDX-License-Identifier: AGPL-3.0-or-later
//! FCD parsing and validation stay at the model-intake adapter boundary.

use filament_exact::Integer;
use fsl_foundation::Code;
use fsl_model_intake::{package_input, parse_document, parse_document_with_causes, IntakeLimits};
use fsl_semantics::model::domain_package::{DomainPackageRecord, ScalarValueDomain};
use fsl_semantics::model::intake::read_records;
use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const HANDOFF_FIXTURE: &str =
    include_str!("../../../examples/checked-handoff/model.semantic-ir.json");
const HANDOFF_PACKAGE: &str = "agent-ix/checked-handoff";
const RATIO: &str = "ix://agent-ix/checked-handoff/Ratio";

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
