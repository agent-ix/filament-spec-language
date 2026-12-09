// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-278, FR-286: a driver serializes actual parse results through the
//! public replay facade, preserving the producer's diagnostics.
//! These parse regressions supplement the check, package and execute
//! acceptance tests; they establish no compile-composition or I2 parity.

use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::catalog::{Category, InternalFault};
use fsl_foundation::diagnostic::StageFailure;
use fsl_replay::spine::{parse, CompileRefusal, ParseRequest, SpineLimits, SpineStage};
use fsl_replay::{OutcomeDocument, SourceIdentity};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const FIXTURE: &[u8] = include_bytes!("../../../tests/fixtures/spine-compile.native");
const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";

fn identity() -> SourceIdentity {
    SourceIdentity::new("agent-ix", "test:parse-outcome")
}

fn document_json(document: &OutcomeDocument) -> Value {
    let bytes = document.to_bytes().expect("the document encodes");
    assert_eq!(
        bytes,
        document.to_bytes().expect("encoding is deterministic")
    );
    serde_json::from_slice(&bytes).expect("the document is JSON")
}

fn expected(stage: Value, category: &str, diagnostics: Value) -> Value {
    json!({
        "format": "filament-outcome/1",
        "operation": "parse",
        "last_stage": stage,
        "category": category,
        "items": [],
        "diagnostics": diagnostics,
        "artifacts": [],
        "result": null
    })
}

fn diagnostic(refusal: &CompileRefusal) -> Value {
    let locus = refusal.region().map(|region| {
        json!({
            "kind": "region",
            "source": region.source(),
            "start": region.start(),
            "end": region.end()
        })
    });
    let mut expected = json!({
        "cause": refusal.cause(),
        "code": refusal.code().as_str(),
        "locus": locus,
        "details": null,
        "message": refusal.to_string()
    });
    if let Some(hint) = fsl_replay::outcome::hint::hint_for(refusal.code(), refusal.cause(), None) {
        expected["hint"] = json!(hint);
    }
    expected
}

fn parsed_report(report: &fsl_replay::spine::ParseReport) -> Value {
    json!({
        "kind": "parsed",
        "source": report.source,
        "path": report.path,
        "bytes": report.bytes.to_string(),
        "usage": [
            {"setting": "s1.input_bytes", "bound": report.limits.source_bytes.to_string(),
                "used": report.bytes.to_string()},
            {"setting": "s1.tokens", "bound": report.limits.tokens.to_string(),
                "used": report.tokens.to_string()},
            {"setting": "s1.nodes", "bound": report.limits.nodes.to_string(),
                "used": report.nodes.to_string()},
            {"setting": "s1.work_units", "bound": report.limits.work_units.to_string(),
                "used": report.work_units.to_string()},
        ],
    })
}

/// Parsing the admitted fixture produces syntax only, without a package or
/// evaluation payload.
#[trace("FR-286-AC-3")]
#[trace("TC-015", "FR-010-AC-1")]
#[test]
fn a_driver_serializes_parse_success_at_s2_without_artifacts() {
    let source = identity();
    let result = parse(
        &ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: FIXTURE,
        },
        SpineLimits::default().source,
        &Cancel::new(),
    );
    let parsed = result.as_ref().expect("the admitted fixture parses");
    assert_eq!(parsed.value().source().text().as_bytes(), FIXTURE);
    let document = OutcomeDocument::from_parse(&result);
    assert_eq!(document.category(), Category::Success);
    assert_eq!(document.category().exit_code(), 0);
    let syntax = parsed.value().syntax();
    let mut wanted = expected(json!("S2"), "success", json!([]));
    wanted["result"] = parsed_report(&fsl_replay::spine::ParseReport {
        source: syntax.source().reference().clone(),
        path: "unit.native".to_owned(),
        bytes: FIXTURE.len(),
        limits: SpineLimits::default().source,
        tokens: syntax.cst().tokens().len(),
        nodes: syntax.cst().nodes().len(),
        work_units: parsed.work().s1,
    });
    assert_eq!(document_json(&document), wanted);
}

/// Both S1 syntax refusal and an unselected extension retain the actual
/// producer's code, cause, message and located source region.
#[trace("FR-278-AC-2", "FR-286-AC-3")]
#[trace("TC-015", "FR-010-AC-2", "FR-010-AC-9")]
#[test]
fn a_driver_serializes_parse_refusals_with_the_original_locus() {
    let source = identity();
    let cases = [
        (
            "function f using v(: Boolean pure { true }",
            "invalid_syntax",
            SpineStage::Source,
            "S1",
            Category::Refusal,
            "refusal",
            20,
        ),
        (
            "retention Audit { subject: \"audit\", days: 30 }",
            "unsupported_construct",
            SpineStage::Source,
            "S1",
            Category::Unsupported,
            "unsupported",
            21,
        ),
    ];
    for (declaration, code, stage, wire_stage, category, wire_category, exit) in cases {
        let text = format!("{HEADER}{declaration}\n");
        let result = parse(
            &ParseRequest {
                source: &source,
                path: "unit.native",
                bytes: text.as_bytes(),
            },
            SpineLimits::default().source,
            &Cancel::new(),
        );
        let (refusal, report): (&CompileRefusal, Option<&fsl_replay::spine::ParseReport>) =
            match result.as_ref().expect_err("the source refuses") {
                StageFailure::Refused(refusal) => (refusal.as_ref(), None),
                StageFailure::RefusedWithPayload(refusal, payload) => {
                    (refusal.as_ref().as_ref(), payload.parsed.as_deref())
                }
                other => panic!("the source must produce a typed refusal: {other:?}"),
            };
        assert_eq!(refusal.code().as_str(), code);
        assert_eq!(refusal.stage(), stage);
        let region = refusal.region().expect("the actual refusal is located");
        assert!(region.start() < region.end());
        assert!(region.end() <= u64::try_from(text.len()).expect("small source"));
        let document = OutcomeDocument::from_parse(&result);
        assert_eq!(document.category(), category);
        assert_eq!(document.category().exit_code(), exit);
        let mut wanted = expected(
            json!(wire_stage),
            wire_category,
            json!([diagnostic(refusal)]),
        );
        if let Some(report) = report {
            assert_eq!(report.bytes, text.len());
            assert_eq!(report.source.authority(), source.authority.as_str());
            assert_eq!(report.source.identity(), source.identity.as_str());
            assert_eq!(report.path, "unit.native");
            wanted["result"] = parsed_report(report);
        }
        assert_eq!(document_json(&document), wanted);
    }
}

/// Each real source limit settles as incomplete at S1 with the reached
/// limit's own diagnostic, and mints no output identity.
#[trace("FR-277-AC-1", "FR-286-AC-3")]
#[trace("TC-015", "FR-010-AC-4")]
#[test]
fn a_driver_serializes_each_reached_parse_limit() {
    let source = identity();
    let defaults = SpineLimits::default().source;
    let cases = [
        (
            "source_bytes",
            fsl_cst::SyntaxLimits {
                source_bytes: 0,
                ..defaults
            },
        ),
        (
            "tokens",
            fsl_cst::SyntaxLimits {
                tokens: 0,
                ..defaults
            },
        ),
        (
            "nodes",
            fsl_cst::SyntaxLimits {
                nodes: 0,
                ..defaults
            },
        ),
        (
            "work_units",
            fsl_cst::SyntaxLimits {
                work_units: 0,
                ..defaults
            },
        ),
    ];
    for (field, limits) in cases {
        let result = parse(
            &ParseRequest {
                source: &source,
                path: "unit.native",
                bytes: FIXTURE,
            },
            limits,
            &Cancel::new(),
        );
        let StageFailure::Limit(limit) = result.as_ref().expect_err("zero denies a charge") else {
            panic!("{field} must produce a reached limit");
        };
        assert_eq!(limit.configured_bound(), 0, "{field}");
        assert!(limit.actual() > 0, "{field}");
        let refusal = CompileRefusal::Limit(limit.clone());
        // FR-255, FR-869: parse names the setting on its own entry point;
        // request stage_limits belongs to replay.
        let mut message = format!(
            "S1 {} limit {} reached ({})",
            limit.kind().noun(),
            limit.configured_bound(),
            limit.actual()
        );
        if let Some(locus) = limit.locus() {
            message.push_str(&format!(" at {locus}"));
        }
        message.push_str(&format!(
            "; raise it with `--limit {}=<n>`",
            limit.setting().name()
        ));
        let mut expected_diagnostic = diagnostic(&refusal);
        expected_diagnostic["message"] = json!(message);
        let document = OutcomeDocument::from_parse(&result);
        assert_eq!(document.category(), Category::Incomplete);
        assert_eq!(document.category().exit_code(), 22);
        assert_eq!(
            document_json(&document),
            expected(json!("S1"), "incomplete", json!([expected_diagnostic])),
            "{field}"
        );
    }
}

/// Actual parse calls with requested or deadline cancellation have no
/// reached stage and preserve the cancel cause.
#[trace("FR-276-AC-1", "FR-286-AC-3")]
#[test]
fn a_driver_serializes_requested_and_deadline_parse_cancellation() {
    let source = identity();
    for (cause, wire_cause) in [
        (CancelCause::Requested, "requested"),
        (CancelCause::Deadline, "deadline"),
    ] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let result = parse(
            &ParseRequest {
                source: &source,
                path: "unit.native",
                bytes: FIXTURE,
            },
            SpineLimits::default().source,
            &cancel,
        );
        assert!(matches!(result, Err(StageFailure::Cancelled(actual)) if actual == cause));
        let document = OutcomeDocument::from_parse(&result);
        assert_eq!(document.category(), Category::Incomplete);
        assert_eq!(document.category().exit_code(), 22);
        assert_eq!(
            document_json(&document),
            expected(
                Value::Null,
                "incomplete",
                json!([{
                    "cause": wire_cause,
                    "code": "cancelled",
                    "locus": null,
                    "details": null,
                    "message": "the operation was cancelled"
                }])
            )
        );
    }
}

/// This constructed fault exercises the adapter's fault arm; it does not
/// claim that a source triggers an internal parse invariant failure.
#[trace("FR-285-AC-3", "FR-286-AC-3")]
#[test]
fn a_driver_serializes_a_constructed_parse_fault_at_no_stage() {
    let fault = InternalFault::new("S2", "constructed-test-invariant");
    let document = OutcomeDocument::from_parse(&Err(StageFailure::Fault(fault.clone())));
    assert_eq!(document.category(), Category::InternalFailure);
    assert_eq!(document.category().exit_code(), 30);
    assert_eq!(
        document_json(&document),
        expected(
            Value::Null,
            "internal-failure",
            json!([{
                "cause": fault.catalog_code().cause(),
                "code": fault.catalog_code().code(),
                "locus": null,
                "details": null,
                "message": "internal invariant constructed-test-invariant broken in S2"
            }])
        )
    );
}
