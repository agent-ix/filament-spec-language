// SPDX-License-Identifier: AGPL-3.0-or-later
//! Value synthesis over finite record domains on the native run routes.

use super::package_run::{compile_named, names, run, source};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const RECORD_SYNTHESIS: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
record Shipment { scheduled: Boolean; pallets: Int[0, 2]; }
synthesis Pick using v grammar Shipment domain Shipment satisfies { Pick.pallets >= 1 and Pick.scheduled };
synthesis Max using v grammar Shipment domain Shipment maximize Max.pallets satisfies { Max.scheduled };
synthesis Missing using v grammar Shipment domain Shipment satisfies { Missing.pallets > 2 };
record Schedule { earliestMinute: Int[0, 1440]; minutes: Int[0, 1440]; available: Boolean; }
synthesis Best using v grammar Schedule domain Schedule minimize Best.minutes satisfies { Best.available };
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
        (
            json!({"declaration": "Best", "limits": {"max_candidates": 3, "max_work": 2}}),
            0,
        ),
        (
            json!({"declaration": "Best", "limits": {"max_candidates": 3, "max_work": 1}}),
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
    assert_eq!(optimized["explored"], json!({"visited": 2, "work": 2}));

    assert_eq!(results[2]["status"], "no-candidate");
    assert_eq!(results[2]["explored"], json!({"visited": 6, "work": 6}));
    assert_eq!(results[3]["status"], "incomplete");
    assert_eq!(results[3]["explored"], json!({"visited": 2, "work": 2}));
    assert_eq!(results[3]["cause"]["setting"], "synthesis.max_candidates");

    let best = &results[4];
    assert_eq!(best["check"], "validated");
    assert_eq!(best["optimal"], true);
    assert_eq!(best["explored"], json!({"visited": 2, "work": 2}));
    assert_eq!(best["lineage"]["index"], 1);
    assert_eq!(
        best["objective"]["value"],
        json!({"type": "integer", "value": "0"})
    );
    assert_eq!(
        best["candidate"]["fields"],
        json!([
            {"name": "earliestMinute", "value": {"type": "integer", "value": "0"}},
            {"name": "minutes", "value": {"type": "integer", "value": "0"}},
            {"name": "available", "value": {"type": "boolean", "value": true}},
        ])
    );
    assert_eq!(results[5]["status"], "incomplete");
    assert_eq!(results[5]["explored"], json!({"visited": 1, "work": 1}));
    assert_eq!(results[5]["cause"]["setting"], "synthesis.max_work");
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
    assert_eq!(result["stage"], "check", "{result}");
    assert_eq!(result["code"], "unsupported_projection", "{result}");
    assert_eq!(result["cause"], "unbounded-extent", "{result}");
    let span = &result["details"]["span"];
    let start = usize::try_from(span["start"]["byte"].as_u64().unwrap()).unwrap();
    let end = usize::try_from(span["end"]["byte"].as_u64().unwrap()).unwrap();
    assert_eq!(unit.get(start..end), Some("Shipment"), "{result}");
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

#[test]
#[trace("FSpec-FR-194-AC-3")]
fn maximum_text_bound_still_visits_nonempty_candidates() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
record Label { label: Text[0, 18446744073709551615; binary-utf8]; }
synthesis Pick using v grammar Label domain Label satisfies { size(Pick.label) > 0 };
"#;
    std::fs::write(path.join("unit.native"), unit).unwrap();
    let (exit, from_source) = run(
        path,
        json!({"models": [], "program": {"source": source("unit.native")},
              "synthesis": {"declaration": "Pick"}}),
    );
    assert_eq!(exit, 0, "{from_source}");
    let candidate = &from_source["synthesis"];
    assert_eq!(candidate["check"], "validated", "{from_source}");
    assert_eq!(candidate["explored"], json!({"visited": 2, "work": 2}));
    compile_named(
        path,
        unit,
        source("unit.native")["identity"].as_str().unwrap(),
    );
    let (exit, from_package) = run(
        path,
        json!({"models": [], "package": {"directory": "handoff"},
              "synthesis": {"declaration": "Pick"}}),
    );
    assert_eq!(exit, 0, "{from_package}");
    assert_eq!(from_package["synthesis"], *candidate);
}

#[test]
#[trace("FSpec-FR-194-AC-4", "FSpec-FR-194-AC-10")]
fn text_ranks_follow_the_authored_lexicographic_domain() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
record Label { label: Text[0, 15; binary-utf8]; }
synthesis Pick using v grammar Label domain Label satisfies { size(Pick.label) = 15 };
"#;
    let unit_source = source("unit.native");
    std::fs::write(path.join("unit.native"), unit).unwrap();
    let selection = json!({"declaration": "Pick", "limits": {"max_candidates": 16}});
    let (exit, source_result) = run(
        path,
        json!({"models": [], "program": {"source": unit_source}, "synthesis": selection}),
    );
    assert_eq!(exit, 0, "{source_result}");
    let candidate = &source_result["synthesis"];
    assert_eq!(candidate["check"], "validated", "{source_result}");
    assert_eq!(candidate["lineage"]["index"], 15, "{source_result}");
    assert_eq!(candidate["explored"], json!({"visited": 16, "work": 16}));

    compile_named(path, unit, unit_source["identity"].as_str().unwrap());
    let (exit, package_result) = run(
        path,
        json!({"models": [], "package": {"directory": "handoff"}, "synthesis": selection}),
    );
    assert_eq!(exit, 0, "{package_result}");
    assert_eq!(package_result["synthesis"], *candidate);

    let (exit, result) = run(
        path,
        json!({"models": [], "package": {"directory": "handoff"}, "synthesis": {
            "declaration": "Pick", "limits": {"max_candidates": 16},
            "accounting": {"text_input_bytes": 14}
        }}),
    );
    assert_eq!(exit, 22, "{result}");
    assert_eq!(result["synthesis"]["status"], "incomplete", "{result}");
    assert_eq!(result["synthesis"]["explored"]["visited"], 15, "{result}");
    assert_eq!(
        result["synthesis"]["cause"]["setting"], "accounting.text_input_bytes",
        "{result}"
    );
}

#[test]
#[trace("FSpec-FR-194-AC-9")]
fn refuses_a_record_domain_that_does_not_fit_its_grammar() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
record Access { enabled: Boolean; }
record Delay { minutes: Int[0, 2]; }
function allows using v(a: Access): Boolean pure { a.enabled }
synthesis Pick using v grammar Access domain Delay satisfies { Pick.minutes = 0 };
"#;
    std::fs::write(path.join("unit.native"), unit).unwrap();
    let (exit, result) = run(
        path,
        json!({"models": [], "program": {"source": source("unit.native")},
              "synthesis": {"declaration": "Pick"}}),
    );
    assert_eq!(exit, 20, "{result}");
    names(&result, "ill_typed");
    names(&result, "type-mismatch");
    assert!(result.get("synthesis").is_none(), "{result}");

    let valid = unit.replace("grammar Access domain Delay", "grammar Delay domain Delay");
    let source_wire = source("unit.native");
    compile_named(path, &valid, source_wire["identity"].as_str().unwrap());
    let package = path.join("handoff/checked-package.json");
    let mut wire: Value = serde_json::from_slice(&std::fs::read(&package).unwrap()).unwrap();
    let nodes = wire["semantic_graph"]["nodes"].as_array_mut().unwrap();
    let access = nodes
        .iter()
        .find(|node| node["node_id"]["path"] == json!(["Access"]))
        .unwrap()["node_id"]
        .clone();
    let claim = nodes
        .iter_mut()
        .find(|node| node["semantic_form"] == "synthesis_request")
        .unwrap();
    let grammar = claim["body"]["members"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|member| member["name"] == "grammar")
        .unwrap();
    grammar["value"]["target"] = access.clone();
    let dependencies = claim["dependencies"].as_array_mut().unwrap();
    dependencies.push(access);
    dependencies.sort_by_cached_key(|node| {
        serde_json::from_value::<filament_contract_model::CheckedNodeId>(node.clone()).unwrap()
    });
    std::fs::write(package, serde_json::to_vec(&wire).unwrap()).unwrap();
    let (exit, result) = run(
        path,
        json!({"models": [], "package": {"directory": "handoff"},
              "synthesis": {"declaration": "Pick"}}),
    );
    assert_eq!(exit, 20, "{result}");
    names(&result, "checked synthesis read");
    assert!(result.get("synthesis").is_none(), "{result}");
}
