// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tool-subject CLI-verb vectors run the `fsl` driver and settle on its typed refusal.

use std::ffi::OsString;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::sync::Mutex;

use ix_trace_rs::trace;
use serde_json::{json, Value};

/// `FSL_DRIVER` is process-global, so the tests take turns.
static DRIVER: Mutex<()> = Mutex::new(());

const REFUSAL_DOCUMENT: &str = r#"{"format":"filament-outcome/1","operation":"prove","category":"unsupported","diagnostics":[{"code":"unsupported_operation","cause":"operation-not-routed","details":{"verb":"prove"},"locus":null,"message":"prove is not routed"}],"items":[],"result":null}"#;

fn driver(directory: &Path, document: &str, exit: u8) -> std::path::PathBuf {
    let path = directory.join("fsl-driver");
    fs::write(
        &path,
        format!("#!/bin/sh\ncat <<'DOC'\n{document}\nDOC\nexit {exit}\n"),
    )
    .unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    path
}

fn expected(code: &str) -> Value {
    json!({"disposition":"refusal","code":code,"cause":"operation-not-routed","details":{"detail":{"verb":"prove"},"exit_code":21,"locus":{"kind":"invocation","argv":["fsl","prove","--format","json"]}}})
}

/// Qualify a one-vector tool/prove corpus against the given driver and expectation.
fn qualify(driver: &Path, expected: Value) -> Value {
    let _turn = DRIVER.lock().unwrap_or_else(|poison| poison.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let corpus = temp.path().join("corpus");
    fs::create_dir_all(corpus.join("inputs")).unwrap();
    fs::write(corpus.join("inputs/unit.native"), "").unwrap();
    let value = json!({
        "contract_version":"filament.conformance-corpus/v1",
        "vectors":[{"id":"V1-TOOL-004-prove", "capability_id":"V1-TOOL-004", "class":"refusal", "subject":{"consumer_type":"tool","operation":"prove"}, "applicability":{"consumer_types":["tool"]}, "input":{"files":[{"kind":"source","path":"inputs/unit.native"}]}, "expected":expected}],
        "results":[], "coverage":{"primary":[{"capability_id":"V1-TOOL-004","applicability":{"consumer_types":["tool"],"semantic_profiles":["filament.value.complete/v1"]}}],"criteria_rollups":[],"consumer_rollups":[]}
    });
    fs::write(
        corpus.join("complete-v1.json"),
        serde_json_canonicalizer::to_vec(&value).unwrap(),
    )
    .unwrap();
    let fspec = xtask::published_fspec::directory("proposals/");
    std::env::set_var("FSL_DRIVER", driver);
    let execution = xtask::qualify::execute(&xtask::qualify::QualifyInputs {
        fspec: fspec.path().to_path_buf(),
        operands: vec![OsString::from("--corpus"), corpus.into_os_string()],
        matrix: None,
        parity: None,
        parity_count: Some(8),
    })
    .expect("the fixture corpus is valid");
    serde_json::from_str(&execution.outcome.stdout).unwrap()
}

fn counts(report: &Value) -> (u64, u64, u64) {
    let class = &report["capabilities"][0]["vector_counts"]["refusal"];
    (
        class["executed"].as_u64().unwrap(),
        class["unexecuted"].as_u64().unwrap(),
        class["outcomes"]["passed"].as_u64().unwrap(),
    )
}

#[test]
#[trace("FR-350-AC-43")]
fn a_tool_verb_vector_settles_passed_on_the_drivers_typed_refusal() {
    let temp = tempfile::tempdir().unwrap();
    let report = qualify(
        &driver(temp.path(), REFUSAL_DOCUMENT, 21),
        expected("unsupported_operation"),
    );
    assert_eq!(report["counts"]["passed"], 1, "{report}");
    assert_eq!(counts(&report), (1, 0, 1), "{report}");
}

#[test]
#[trace("FR-350-AC-43")]
fn a_tool_verb_vector_settles_failed_when_expected_code_or_exit_differs() {
    let temp = tempfile::tempdir().unwrap();
    let mutated = qualify(
        &driver(temp.path(), REFUSAL_DOCUMENT, 21),
        expected("unsupported_other"),
    );
    assert_eq!(mutated["counts"]["failed"], 1, "{mutated}");
    assert_eq!(
        mutated["capabilities"][0]["vectors"][0]["outcome"],
        "failed"
    );
    let exit = qualify(
        &driver(temp.path(), REFUSAL_DOCUMENT, 22),
        expected("unsupported_operation"),
    );
    assert_eq!(exit["counts"]["failed"], 1, "{exit}");
}

#[test]
#[trace("FR-350-AC-43")]
fn a_missing_driver_is_that_vectors_tool_failure() {
    let temp = tempfile::tempdir().unwrap();
    let report = qualify(
        &temp.path().join("absent"),
        expected("unsupported_operation"),
    );
    assert_eq!(report["counts"]["tool-failure"], 1, "{report}");
}
