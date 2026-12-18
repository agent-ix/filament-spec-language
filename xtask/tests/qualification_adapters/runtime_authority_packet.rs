// SPDX-License-Identifier: AGPL-3.0-or-later
//! Negative corpus data and the original positive; positive counters are owner-pinned (QSL-4221).

use std::ffi::OsString;
use std::fs;

use filament_eval::ExecutionBackendChoice;
use filament_exact::Cancel;
use fsl_eval::execution::Interpreter;
use fsl_qualification::{run_parity, BackendEntry, ParityInputs, ParityLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::Fixture;

const SOURCE: &[u8] = include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_authority_packet/negative-empty-progress/monitor.native");
const EXPECTED: &[u8] = include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_authority_packet/negative-empty-progress/expected-observation.json");

fn packet() -> Fixture {
    let expected: Value = serde_json::from_slice(EXPECTED).unwrap();
    let mut fixture = Fixture::new(
        "runtime",
        "run",
        std::str::from_utf8(SOURCE).unwrap(),
        json!({"disposition":"value","value":expected}),
    );
    fixture.value["vectors"][0]["class"] = json!("refusal");
    fixture.value["vectors"][0]["id"] = json!("V1-RUN-006-independent-empty-progress");
    fixture.value["vectors"][0]["capability_id"] = json!("V1-RUN-006");
    fixture.value["coverage"]["primary"][0]["capability_id"] = json!("V1-RUN-006");
    // A negative is insufficient to qualify the Runtime block. This temporary
    // corpus deliberately leaves the actual adjacent query capability uncovered.
    fixture.value["coverage"]["primary"].as_array_mut().unwrap().push(json!({"capability_id":"V1-RUN-007","applicability":{"consumer_types":["runtime"],"semantic_profiles":["filament.value.complete/v1"]}}));
    fixture.value["vectors"][0]["input"]["files"] = json!([]);
    for (kind,path,bytes) in [
        ("input","inputs/fixture.json",include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_authority_packet/negative-empty-progress/fixture.json").as_slice()),
        ("source","inputs/monitor.native",SOURCE),
        ("model","inputs/model.semantic-ir.json",include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_authority_packet/negative-empty-progress/model.semantic-ir.json").as_slice()),
        ("bytes","inputs/progress.json",include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_authority_packet/negative-empty-progress/progress.json").as_slice()),
    ] { fixture.file(kind,path,bytes); }
    fixture.write();
    fixture
}

const POSITIVE_ID: &str = "V1-RUN-006-independent-original-positive";
const POSITIVE_EXPECTED: &[u8] = include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_authority_packet/positive-original/expected-observation.json");

/// The original source, model and progress descriptor only. The expected
/// value is the vector's expectation and never an input.
fn positive_packet() -> Fixture {
    let expected: Value = serde_json::from_slice(POSITIVE_EXPECTED).unwrap();
    let mut fixture = Fixture::new(
        "runtime",
        "run",
        std::str::from_utf8(SOURCE).unwrap(),
        json!({"disposition":"value","value":expected}),
    );
    fixture.value["vectors"][0]["id"] = json!(POSITIVE_ID);
    fixture.value["vectors"][0]["capability_id"] = json!("V1-RUN-006");
    fixture.value["coverage"]["primary"][0]["capability_id"] = json!("V1-RUN-006");
    fixture.value["coverage"]["primary"].as_array_mut().unwrap().push(json!({"capability_id":"V1-RUN-007","applicability":{"consumer_types":["runtime"],"semantic_profiles":["filament.value.complete/v1"]}}));
    fixture.value["vectors"][0]["input"]["files"] = json!([]);
    for (kind,path,bytes) in [
        ("input","inputs/fixture.json",include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_authority_packet/positive-original/fixture.json").as_slice()),
        ("source","inputs/monitor.native",SOURCE),
        ("model","inputs/model.semantic-ir.json",include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_authority_packet/positive-original/model.semantic-ir.json").as_slice()),
        ("bytes","inputs/progress.request.json",include_bytes!("../../../fsl-conformance/tests/fixtures/runtime_authority_packet/positive-original/progress.request.json").as_slice()),
    ] { fixture.file(kind,path,bytes); }
    fixture.write();
    fixture
}

fn execute(fixture: &Fixture) -> Value {
    fixture.write();
    let reports =
        fsl_qualification::qualification::runtime_owner_test_fixture::execute_corpus_vectors(
            &fixture.fspec,
            &[
                OsString::from("--corpus"),
                fixture.corpus.clone().into_os_string(),
                OsString::from("--limit"),
                OsString::from("i2.work_units=100000000"),
            ],
        )
        .unwrap();
    // No lifecycle, parity or whole-corpus qualification verdict is produced.
    Value::Array(reports)
}

fn vector(report: &Value) -> &Value {
    report
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["id"] == "V1-RUN-006-independent-empty-progress")
        .unwrap()
}

#[test]
#[trace("FR-1062-AC-1", "FR-1062-AC-3", "FR-1060-AC-5")]
fn independent_empty_progress_corpus_negative_compares_all_expected_fields() {
    let mut fixture = packet();
    let report = execute(&fixture);
    let actual = &vector(&report)["actual"];
    assert_eq!(vector(&report)["outcome"], "passed");
    let expected: Value = serde_json::from_slice(EXPECTED).unwrap();
    assert_eq!(
        actual, &expected,
        "the whole independently authored observation remains material"
    );
    let mut changes = vec![
        ("/payload/stage/variant".to_owned(), json!("producer")),
        ("/payload/cause/variant".to_owned(), json!("producer")),
        (
            "/payload/cause/payload/code".to_owned(),
            json!("QOBS-AUTH-INVALID-JSON"),
        ),
        (
            "/payload/cause/payload/detail".to_owned(),
            json!("different original detail"),
        ),
    ];
    for field in expected["payload"]["cause"]["payload"]["usage"]
        .as_object()
        .unwrap()
        .keys()
    {
        changes.push((format!("/payload/cause/payload/usage/{field}"), json!(1)));
    }
    for field in expected["budget"].as_object().unwrap().keys() {
        if field == "consumed" {
            changes.push(("/budget/consumed/work".to_owned(), json!(1)));
            changes.push(("/budget/consumed/storage".to_owned(), json!(1)));
        } else {
            changes.push((
                format!("/budget/{field}"),
                json!("different independent ledger field"),
            ));
        }
    }
    for (pointer, replacement) in changes {
        let mut changed = expected.clone();
        *changed.pointer_mut(&pointer).unwrap() = replacement;
        fixture.value["vectors"][0]["expected"]["value"] = changed;
        let report = execute(&fixture);
        assert_eq!(vector(&report)["outcome"], "failed", "{pointer}");
        assert_eq!(
            &vector(&report)["actual"],
            actual,
            "{pointer} cannot decorate the native result"
        );
    }
}

fn positive_vector(report: &Value) -> &Value {
    report
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["id"] == POSITIVE_ID)
        .unwrap()
}

/// Full positive: the original descriptor through the real producer and
/// native owner reproduces the whole expected observation. The expected value
/// is an oracle value byte-compared with the owner's package (its derivation
/// read owner-dumped doc-held nodes, see the fixture's r15-provenance). The
/// four budget counters are owner-observed regression pins, not independently
/// derived (QSL-4221). The package and the work and read-storage pins carry the
/// authored temporal interval retention of FR-322-AC-662 (QSL-4284); the
/// Contract IR #1337 validates FSL #6235's retained clause-population census;
/// after the root-only accounting identity cutover the owner observes 328,866
/// work and 85,117,768 read-storage bytes. The fixture README residuals are for
/// the R6 package.
#[test]
#[trace("FR-1060-AC-1")]
fn independent_original_positive_corpus_matches_whole_expected_value() {
    let fixture = positive_packet();
    let report = execute(&fixture);
    let row = positive_vector(&report);
    let expected: Value = serde_json::from_slice(POSITIVE_EXPECTED).unwrap();
    let budget = &row["actual"]["budget"];
    let pinned = &expected["budget"];
    assert_eq!(
        budget["read_storage_consumed"], pinned["read_storage_consumed"],
        "{budget}"
    );
    assert_eq!(
        budget["consumed"]["work"], pinned["consumed"]["work"],
        "{budget}"
    );
    assert_eq!(
        budget["consumed"]["storage"], pinned["consumed"]["storage"],
        "{budget}"
    );
    assert_eq!(
        budget["last_success_delta"], pinned["last_success_delta"],
        "{budget}"
    );
    assert_eq!(&row["actual"], &expected, "whole expected observation");
    assert_eq!(row["outcome"], "passed");
}

/// Bounded expected-field controls: each changed expected field (counters pin+1,
/// one package_bytes byte, owner, variant) must fail the comparison and cannot
/// alter the native observation.
#[test]
#[trace("FR-1060-AC-1")]
fn independent_original_positive_expected_fields_are_compared() {
    let mut fixture = positive_packet();
    let expected: Value = serde_json::from_slice(POSITIVE_EXPECTED).unwrap();
    let actual = positive_vector(&execute(&fixture))["actual"].clone();
    let plus_one = |pointer: &str| json!(expected.pointer(pointer).unwrap().as_u64().unwrap() + 1);
    let mut package = expected["payload"]["package_bytes"]
        .as_str()
        .unwrap()
        .to_owned();
    let flipped = if package.pop().unwrap() == 'x' {
        'y'
    } else {
        'x'
    };
    package.push(flipped);
    for (pointer, replacement) in [
        ("/budget/consumed/work", plus_one("/budget/consumed/work")),
        (
            "/budget/consumed/storage",
            plus_one("/budget/consumed/storage"),
        ),
        (
            "/budget/read_storage_consumed",
            plus_one("/budget/read_storage_consumed"),
        ),
        (
            "/budget/last_success_delta/work",
            plus_one("/budget/last_success_delta/work"),
        ),
        ("/payload/checked_tick_period/numerator", json!("3")),
        ("/payload/package_bytes", json!(package)),
        ("/owner", json!("not-the-owner")),
        ("/variant", json!("not-the-variant")),
    ] {
        let mut changed = expected.clone();
        *changed.pointer_mut(pointer).unwrap() = replacement;
        fixture.value["vectors"][0]["expected"]["value"] = changed;
        let report = execute(&fixture);
        assert_eq!(positive_vector(&report)["outcome"], "failed", "{pointer}");
        assert_eq!(
            positive_vector(&report)["actual"],
            actual,
            "{pointer} cannot decorate the native result"
        );
    }
}

#[test]
#[trace("FR-1062-AC-4", "FR-1063-AC-4")]
fn owner_fixtures_are_not_selected_beside_a_genuine_function_parity_call() {
    let fixture = packet();
    fs::write(fixture.corpus.join("function.native"),"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction inc using v(x: Int[0,9]): Int[0,10] pure { x + 1 }\n").unwrap();
    fs::write(
        fixture.corpus.join("call.json"),
        br#"{"function":"inc","arguments":[{"kind":"integer","decimal":"4"}],"accounting":{}}"#,
    )
    .unwrap();
    let mut corpus = fixture.value.clone();
    corpus["vectors"].as_array_mut().unwrap().push(json!({"id":"real-function-neighbor","subject":{"consumer_type":"runtime","operation":"run"},"applicability":{"consumer_types":["runtime"]},"input":{"files":[{"kind":"source","path":"function.native"},{"kind":"call","path":"call.json"}]}}));
    fs::write(
        fixture.corpus.join("query-owner.json"),
        br#"{"fixture":"closed-population-query"}"#,
    )
    .unwrap();
    // Intake selection is deliberately not admission: the genuine corpus
    // adapter owns this query descriptor's missing-coordinate refusal.
    corpus["vectors"].as_array_mut().unwrap().push(json!({"id":"query-owner-domain","subject":{"consumer_type":"runtime","operation":"run"},"applicability":{"consumer_types":["runtime"]},"input":{"files":[{"kind":"input","path":"query-owner.json"}]}}));
    fs::write(
        fixture.corpus.join("complete-v1.json"),
        serde_json::to_vec(&corpus).unwrap(),
    )
    .unwrap();
    let interpreter = Interpreter;
    let backends: [BackendEntry<'_>; 1] = [(ExecutionBackendChoice::Jit, &interpreter, None)];
    let report = run_parity(
        &backends,
        &ParityInputs {
            count: 0,
            ..ParityInputs::new(&fixture.corpus)
        },
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(report.units, 1);
    // Includes the authored refusal vector the capability requires.
    assert_eq!(report.not_selected, 3);
    assert_eq!(report.backends[0].compared, 1);
    assert_eq!(report.backends[0].total_findings, 0);
    assert!(report.unbuildable.is_empty());
    assert_eq!(report.exit_code(), 0);
}
