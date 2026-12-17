// SPDX-License-Identifier: AGPL-3.0-or-later
//! Value synthesis over finite record domains on the native run routes.

use super::package_run::{compile_named, names, run, source};
use ix_trace_rs::trace;
use serde_json::json;

const RECORD_SYNTHESIS: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
record Shipment { scheduled: Boolean; pallets: Int[0, 2]; }
synthesis Pick using v grammar Shipment domain Shipment satisfies { Pick.pallets >= 1 and Pick.scheduled };
synthesis Max using v grammar Shipment domain Shipment maximize Max.pallets satisfies { Max.scheduled };
synthesis Missing using v grammar Shipment domain Shipment satisfies { Missing.pallets > 2 };
"#;

#[test]
#[trace("FSpec-FR-194-AC-3", "FSpec-FR-194-AC-4", "FSpec-FR-194-AC-5")]
#[trace("FSpec-FR-194-AC-10", "FSpec-FR-823-AC-1")]
fn agrees_from_source_and_package() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path();
    let source_wire = source("unit.native");
    std::fs::write(path.join("unit.native"), RECORD_SYNTHESIS).unwrap();
    let cases = [
        (json!({"declaration": "Pick"}), 0),
        (json!({"declaration": "Max"}), 0),
        (
            json!({"declaration": "Missing", "limits": {"max_candidates": 6}}),
            10,
        ),
        (
            json!({"declaration": "Missing", "limits": {"max_candidates": 2}}),
            22,
        ),
    ];
    let mut results = Vec::new();
    for (selection, expected_exit) in &cases {
        let (exit, result) = run(
            path,
            json!({"models": [], "program": {"source": source_wire}, "synthesis": selection}),
        );
        assert_eq!(exit, *expected_exit, "{result}");
        results.push(result["synthesis"].clone());
    }
    compile_named(
        path,
        RECORD_SYNTHESIS,
        source_wire["identity"].as_str().unwrap(),
    );
    for ((selection, expected_exit), source_result) in cases.iter().zip(&results) {
        let (exit, result) = run(
            path,
            json!({"models": [], "package": {"directory": "handoff"}, "synthesis": selection}),
        );
        assert_eq!(exit, *expected_exit, "{result}");
        assert_eq!(&result["synthesis"], source_result, "{result}");
    }

    let candidate = &results[0];
    assert_eq!(candidate["status"], "candidate");
    assert_eq!(candidate["check"], "validated");
    assert_eq!(candidate["candidate"]["type"], "record");
    assert_eq!(
        candidate["candidate"]["fields"],
        json!([
            {"name": "scheduled", "value": {"type": "boolean", "value": true}},
            {"name": "pallets", "value": {"type": "integer", "value": "1"}},
        ])
    );
    assert_eq!(candidate["explored"], json!({"visited": 5, "work": 5}));
    assert_eq!(candidate["lineage"]["index"], 4);
    assert_eq!(candidate["lineage"]["symmetry"], "identity");

    let optimized = &results[1];
    assert_eq!(optimized["check"], "validated");
    assert_eq!(optimized["optimal"], true);
    assert_eq!(
        optimized["objective"]["value"],
        json!({"type": "integer", "value": "2"})
    );
    assert_eq!(optimized["explored"], json!({"visited": 2, "work": 8}));

    assert_eq!(results[2]["status"], "no-candidate");
    assert_eq!(results[2]["explored"], json!({"visited": 6, "work": 6}));
    assert_eq!(results[3]["status"], "incomplete");
    assert_eq!(results[3]["explored"], json!({"visited": 2, "work": 2}));
    assert_eq!(results[3]["cause"]["setting"], "synthesis.max_candidates");
}

#[test]
#[trace("FR-754-AC-2", "FSpec-FR-194-AC-8")]
fn refuses_an_unbounded_field_before_search() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
record Shipment { pallets: Integer; }
synthesis Pick using v grammar Shipment domain Shipment satisfies { true };
"#;
    std::fs::write(path.join("unit.native"), unit).unwrap();
    let (exit, result) = run(
        path,
        json!({"models": [], "program": {"source": source("unit.native")},
              "synthesis": {"declaration": "Pick"}}),
    );
    assert_eq!(exit, 21, "{result}");
    names(&result, "unbounded-extent");
    names(&result, "domain.pallets.Integer");
    assert!(result.get("synthesis").is_none(), "{result}");
}

#[test]
#[trace("FSpec-FR-194-AC-3")]
fn refuses_an_unsupported_scalar() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
type Flag = Boolean;
synthesis Pick using v grammar Flag domain Flag satisfies { Pick };
"#;
    std::fs::write(path.join("unit.native"), unit).unwrap();
    let (exit, result) = run(
        path,
        json!({"models": [], "program": {"source": source("unit.native")},
              "synthesis": {"declaration": "Pick"}}),
    );
    assert_eq!(exit, 20, "{result}");
    names(
        &result,
        "requires a finite integer domain or a supported finite record domain",
    );
    assert!(result.get("synthesis").is_none(), "{result}");
}
