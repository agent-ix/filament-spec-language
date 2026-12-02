// SPDX-License-Identifier: AGPL-3.0-or-later
//! Execute the standard's authored protocol questions and compare complete results.

use std::collections::BTreeSet;

use filament_exact::Cancel;
use fsl_analyze::analyze::{analyze_items, Engines};
use fsl_analyze::protocol_analysis::{projection_item, realizability_item, ProjectionRequest};
use fsl_foundation::RequestIndex;
use fsl_replay::protocol_analysis::{
    AssessedRootDraft, BoundsDraft, ProjectionBoundsDraft, RunBudget,
};
use fsl_replay::spine::{read_native_run_result, NativeRunResult};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::protocol_projection::{clause, named};
use crate::protocol_realizability::Fixture;

const VECTORS: &str = "proposals/protocol-analysis/vectors.json";

fn vectors() -> Value {
    let bytes = filament_specification::published_file(VECTORS)
        .expect("the pinned standard publishes protocol analysis vectors");
    let vectors: Value = serde_json::from_slice(bytes).expect("published vectors are JSON");
    assert_eq!(vectors["format"], "filament.protocol-analysis-vectors/v1");
    vectors
}

fn bound(key: &Value, name: &str) -> u64 {
    key["bounds"][name]
        .as_str()
        .expect("an authored decimal bound")
        .parse()
        .expect("the bound fits u64")
}

fn facts(value: &Value) -> Option<BTreeSet<String>> {
    if value.is_null() {
        None
    } else {
        Some(
            value
                .as_array()
                .expect("authored premise facts are an array or null")
                .iter()
                .map(|fact| fact.as_str().expect("a premise fact").to_owned())
                .collect(),
        )
    }
}

fn execute(case: &Value) -> Value {
    let source = case["protocol_source"].as_str().expect("authored source");
    let fixture = Fixture::from_source("pkg", source, &[0]);
    let analysis = &case["expected"]["analysis"];
    let key = &analysis["key"];
    let root = AssessedRootDraft::read_wire(&case["assessed_root"])
        .expect("the authored request root has structural identities");
    let definition_key = Some(
        key["definition_key"]
            .as_str()
            .expect("definition key")
            .to_owned(),
    );
    let index = RequestIndex::new(0);
    let item = match analysis["kind"].as_str().expect("analysis kind") {
        "local-projection" => projection_item(
            index,
            &fixture.admitted,
            ProjectionRequest {
                protocol: clause(&fixture.admitted),
                definition_key,
                role: named(&fixture.admitted, key["role"].as_str().expect("role")),
                profile: Some(key["profile"].as_str().expect("profile").to_owned()),
                bounds: Some(ProjectionBoundsDraft {
                    max_depth: Some(bound(key, "max_depth")),
                }),
                assessed_root: Some(root),
                budget: RunBudget::default(),
            },
        ),
        "realizability" => {
            let mut request = fixture.request(bound(key, "max_depth"));
            request.definition_key = definition_key;
            request.strategy_profile = Some(
                key["strategy_profile"]
                    .as_str()
                    .expect("strategy profile")
                    .to_owned(),
            );
            request.role_knowledge = Some(facts(&key["role_knowledge"]));
            request.environment = Some(facts(&key["environment"]));
            request.bounds = Some(BoundsDraft {
                max_depth: Some(bound(key, "max_depth")),
                max_history: Some(bound(key, "max_history")),
            });
            request.assessed_root = Some(root);
            realizability_item(index, &fixture.admitted, request)
        }
        other => panic!("unserved vector kind {other}"),
    };
    let records = analyze_items(
        &Engines::fsl().expect("real engines register"),
        vec![item],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
    );
    assert_eq!(records.len(), 1, "{}", case["id"]);
    let artifact = records[0]
        .protocol_analysis
        .as_ref()
        .expect("a served protocol result");
    if std::env::var_os("QSL2053_CAPTURE").is_some() {
        let unit = crate::fill::unit_text(source);
        println!(
            "COMMON_CONTEXT {}",
            json!({"model": String::from_utf8(crate::fill::document()).expect("UTF-8 model"),
                "prelude": unit.strip_suffix(source).expect("exact source suffix"),
                "snapshot": String::from_utf8(fixture.documents.snapshots.values().next()
                    .expect("one initial snapshot").clone()).expect("UTF-8 snapshot")})
        );
        let nodes: Vec<_> = fixture
            .admitted
            .resolved_graph()
            .nodes
            .iter()
            .enumerate()
            .filter(|(index, _)| [0, 1, 10, 11, 13].contains(index))
            .map(|(index, node)| json!({"index": index, "node": node}))
            .collect();
        println!(
            "SOURCE_CONTEXT {}",
            json!({"id": case["id"], "nodes": nodes,
                "counterexample": artifact.counterexample().map(|found|
                    found.to_wire().expect("complete counterexample spells"))})
        );
    }
    let record = artifact.record().expect("the artifact has a native result");
    let bytes = record.to_bytes().expect("the native result writes");
    let NativeRunResult::ProtocolAnalysis(read) =
        read_native_run_result(&bytes).expect("the strict reader admits the written result")
    else {
        panic!("the writer emits a protocol-analysis result");
    };
    assert_eq!(read.to_bytes().expect("the native result rewrites"), bytes);
    serde_json::from_slice(&bytes).expect("the native result is JSON")
}

fn compare(actual: &Value, expected: &Value) -> Result<(), String> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!(
            "native result mismatch\nexpected: {expected}\nactual: {actual}"
        ))
    }
}

fn run_set(group: &str) {
    let vectors = vectors();
    let cases = vectors[group].as_array().expect("a published vector set");
    assert!(!cases.is_empty(), "{group} must publish cases");
    let mut executed = 0;
    let mut mismatches = Vec::new();
    for case in cases {
        let actual = execute(case);
        executed += 1;
        if let Err(error) = compare(&actual, &case["expected"]) {
            mismatches.push(format!("{}: {error}", case["id"]));
        }
    }
    assert_eq!(
        executed,
        cases.len(),
        "every published {group} vector executed"
    );
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

#[trace("FSpec-FR-352-AC-14", "FR-574-AC-8")]
#[test]
fn projection_vectors() {
    run_set("projection");
}

#[trace("FSpec-FR-352-AC-14", "FR-574-AC-8")]
#[test]
fn realizability_vectors() {
    run_set("realizability");
}

#[trace("FSpec-FR-352-AC-14", "FR-574-AC-4", "FR-574-AC-5")]
#[test]
fn a_changed_expected_witness_is_reported() {
    let vectors = vectors();
    for group in ["projection", "realizability"] {
        let case = vectors[group]
            .as_array()
            .expect("vector set")
            .iter()
            .find(|case| case["expected"]["analysis"]["label"] == "refuted")
            .expect("a published refutation");
        let actual = execute(case);
        compare(&actual, &case["expected"]).expect("the unchanged witness matches");
        let mut expected = case["expected"].clone();
        expected["witness"]["trace_position"] = json!("3");
        assert!(
            compare(&actual, &expected).is_err(),
            "{group}: changed witness must mismatch"
        );
    }
}

#[trace("FSpec-FR-352-AC-14", "FR-574-AC-8")]
#[test]
fn a_former_refusal_cannot_match_a_served_success() {
    let vectors = vectors();
    for group in ["projection", "realizability"] {
        let cases = vectors[group].as_array().expect("vector set");
        let success = cases
            .iter()
            .find(|case| case["expected"]["analysis"]["label"] == "proved")
            .expect("a published success");
        let refusal = cases
            .iter()
            .find(|case| case["expected"]["analysis"]["label"] == "unsupported")
            .expect("a published boundary refusal");
        let actual = execute(success);
        compare(&actual, &success["expected"]).expect("the served success matches");
        assert!(
            compare(&actual, &refusal["expected"]).is_err(),
            "{group}: a stale refusal must mismatch"
        );
    }
}
