// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent negative corpus data; the complete positive packet remains a gate.

use std::ffi::OsString;
use std::fs;

use filament_eval::ExecutionBackendChoice;
use filament_exact::Cancel;
use fsl_conformance::{run_parity, BackendEntry, ParityInputs, ParityLimits};
use fsl_eval::execution::Interpreter;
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

fn execute(fixture: &Fixture) -> Value {
    fixture.write();
    let interpreter = Interpreter;
    let execution = xtask::qualify::execute(&xtask::qualify::QualifyInputs {
        fspec: fixture.fspec.clone(),
        operands: vec![
            OsString::from("--corpus"),
            fixture.corpus.clone().into_os_string(),
            OsString::from("--limit"),
            OsString::from("i2.work_units=100000000"),
        ],
        // These substitutions isolate corpus comparison; no provider cohort or
        // lifecycle coverage is claimed by this focused negative control.
        matrix: Some(vec![]),
        parity: Some(xtask::qualify::ParityTestOverride {
            reference: &interpreter,
            backends: vec![],
        }),
        parity_count: Some(0),
    })
    .unwrap();
    let report: Value = serde_json::from_str(&execution.outcome.stdout).unwrap();
    assert_eq!(
        execution.outcome.code, 1,
        "a single negative must not qualify this Runtime scope"
    );
    assert_eq!(report["verdict"], "not-qualified");
    report
}

fn vector(report: &Value) -> &Value {
    report["capabilities"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["capability_id"] == "V1-RUN-006")
        .unwrap()["vectors"]
        .as_array()
        .unwrap()
        .first()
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
    assert_eq!(report.not_selected, 2);
    assert_eq!(report.backends[0].compared, 1);
    assert_eq!(report.backends[0].total_findings, 0);
    assert!(report.unbuildable.is_empty());
    assert_eq!(report.exit_code(), 0);
}
