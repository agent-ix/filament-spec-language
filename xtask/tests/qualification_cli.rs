// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL qualification runner behavior (FR-350..FR-353).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use ix_trace_rs::trace;
use serde_json::Value;
use tempfile::TempDir;

#[path = "common/qualification_corpus.rs"]
mod qualification_corpus;

fn fspec_dir() -> TempDir {
    xtask::published_fspec::directory("proposals/")
}

fn fixture_dir() -> (TempDir, PathBuf) {
    let fspec = fspec_dir();
    let fixtures = fspec
        .path()
        .join("proposals/conformance-corpus-v1/fixtures");
    (fspec, fixtures)
}

fn run(arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_xtask"))
        .args(arguments)
        .output()
        .expect("xtask starts")
}

fn utf8(bytes: &[u8]) -> &str {
    std::str::from_utf8(bytes).expect("process output is UTF-8")
}

fn copy_fixture(temp: &TempDir) -> PathBuf {
    let root = temp.path();
    let (_fspec, fixtures) = fixture_dir();
    fs::create_dir_all(root.join("inputs")).unwrap();
    fs::copy(
        fixtures.join("complete-v1.json"),
        root.join("complete-v1.json"),
    )
    .unwrap();
    fs::copy(
        fixtures.join("inputs/native.native"),
        root.join("inputs/native.native"),
    )
    .unwrap();
    fs::copy(
        fixtures.join("inputs/tool-invalid.native"),
        root.join("inputs/tool-invalid.native"),
    )
    .unwrap();
    qualification_corpus::retain_formatter_case(root);
    root.to_path_buf()
}

#[derive(Clone, Copy)]
enum EmptyScopeCorpus {
    MonitorOnly,
    LanguageWithUnknownProfile,
    Mixed,
}

fn write_empty_scope_corpus(temp: &TempDir, kind: EmptyScopeCorpus) -> PathBuf {
    let corpus = copy_fixture(temp);
    let corpus_file = corpus.join("complete-v1.json");
    let mut value: Value = serde_json::from_slice(&fs::read(&corpus_file).unwrap()).unwrap();
    let mut monitor_capability = value["coverage"]["primary"][0].clone();
    monitor_capability["capability_id"] = Value::String("CAP-F".into());
    monitor_capability["applicability"]["consumer_types"] = serde_json::json!(["monitor"]);
    let mut monitor_vector = value["vectors"][0].clone();
    monitor_vector["capability_id"] = Value::String("CAP-F".into());
    monitor_vector["subject"]["consumer_type"] = Value::String("monitor".into());
    monitor_vector["applicability"]["consumer_types"] = serde_json::json!(["monitor"]);

    match kind {
        EmptyScopeCorpus::MonitorOnly => {
            value["coverage"]["primary"] = serde_json::json!([monitor_capability]);
            value["vectors"] = serde_json::json!([monitor_vector]);
            value["coverage"]["consumer_rollups"] = serde_json::json!([{
                "consumer_type": "monitor",
                "capability_ids": ["CAP-F"]
            }]);
        }
        EmptyScopeCorpus::LanguageWithUnknownProfile => {
            let mut capability = value["coverage"]["primary"][0].clone();
            capability["capability_id"] = Value::String("CAP-G".into());
            capability["applicability"]["consumer_types"] = serde_json::json!(["language"]);
            capability["applicability"]["semantic_profiles"] =
                serde_json::json!(["filament.profile.absent/v1"]);
            let mut vector = value["vectors"][0].clone();
            vector["capability_id"] = Value::String("CAP-G".into());
            vector["subject"]["consumer_type"] = Value::String("language".into());
            vector["subject"]["operation"] = Value::String("compile".into());
            vector["applicability"]["consumer_types"] = serde_json::json!(["language"]);
            value["coverage"]["primary"] = serde_json::json!([capability]);
            value["vectors"] = serde_json::json!([vector]);
            value["coverage"]["consumer_rollups"] = serde_json::json!([{
                "consumer_type": "language",
                "capability_ids": ["CAP-G"]
            }]);
        }
        EmptyScopeCorpus::Mixed => {
            let mut language_capability = value["coverage"]["primary"][0].clone();
            language_capability["capability_id"] = Value::String("CAP-G".into());
            language_capability["applicability"]["consumer_types"] =
                serde_json::json!(["language"]);
            language_capability["applicability"]["semantic_profiles"] =
                serde_json::json!(["filament.profile.absent/v1"]);
            let mut language_vector = value["vectors"][0].clone();
            language_vector["id"] = Value::String("CAP-G-vector".into());
            language_vector["capability_id"] = Value::String("CAP-G".into());
            language_vector["subject"]["consumer_type"] = Value::String("language".into());
            language_vector["subject"]["operation"] = Value::String("compile".into());
            language_vector["applicability"]["consumer_types"] = serde_json::json!(["language"]);
            value["coverage"]["primary"] =
                serde_json::json!([monitor_capability, language_capability]);
            value["vectors"] = serde_json::json!([monitor_vector, language_vector]);
            value["coverage"]["consumer_rollups"] = serde_json::json!([
                {"consumer_type":"monitor", "capability_ids":["CAP-F"]},
                {"consumer_type":"language", "capability_ids":["CAP-G"]}
            ]);
        }
    }
    value["coverage"]["criteria_rollups"] = serde_json::json!([]);
    write_canonical(&corpus_file, &value);
    corpus
}

fn write_canonical(path: &Path, value: &Value) {
    let bytes = serde_json_canonicalizer::to_vec(value).expect("canonical corpus");
    fs::write(path, bytes).expect("write canonical corpus");
}

#[test]
#[trace("TC-880", "FR-353-AC-1")]
fn qualify_runs_fspec_formatter_fixture_and_reports_a_qualified_scope() {
    let temp = tempfile::tempdir().unwrap();
    let corpus = copy_fixture(&temp);
    let output = run(&["qualify", "--corpus", corpus.to_str().unwrap()]);

    assert_eq!(output.status.code(), Some(0), "{}", utf8(&output.stderr));
    let report: Value = serde_json::from_slice(&output.stdout).expect("JSON report");
    assert_eq!(report["verdict"], "qualified");
    assert_eq!(report["scope"], serde_json::json!(["V1-TOOL-004"]));
    assert_eq!(report["counts"]["passed"], 1);
    assert_eq!(report["coverage"]["passed"], 1);
    assert_eq!(report["coverage"]["in_scope"], 1);
    assert_eq!(
        report["capabilities"][0]["outcome"], "passed",
        "the fixture's formatter vector is executed through FSL"
    );
}

#[test]
#[trace("TC-880", "FR-353-AC-1")]
fn qualify_runs_the_unmodified_published_formatter_refusal() {
    let temp = tempfile::tempdir().unwrap();
    let corpus = copy_fixture(&temp);
    let corpus_file = corpus.join("complete-v1.json");
    let mut value: Value = serde_json::from_slice(&fs::read(&corpus_file).unwrap()).unwrap();
    let published = filament_specification::published_file(
        "proposals/conformance-corpus-v1/fixtures/complete-v1.json",
    )
    .expect("the pinned standard publishes the corpus");
    let published: Value = serde_json::from_slice(published).unwrap();
    let refusal = published["vectors"]
        .as_array()
        .unwrap()
        .iter()
        .find(|vector| vector["id"] == "V1-TOOL-004-refusal-format-invalid-syntax")
        .expect("the published formatter refusal");
    assert_eq!(
        refusal["expected"]["details"]["locus"]["source"]["identity"],
        "inputs/tool-invalid.native"
    );
    value["vectors"] = serde_json::json!([value["vectors"][0], refusal]);
    write_canonical(&corpus_file, &value);

    let output = run(&["qualify", "--corpus", corpus.to_str().unwrap()]);

    assert_eq!(output.status.code(), Some(0), "{}", utf8(&output.stderr));
    let report: Value = serde_json::from_slice(&output.stdout).expect("JSON report");
    assert_eq!(report["verdict"], "qualified");
    assert_eq!(report["counts"]["passed"], 2);
    assert_eq!(report["coverage"]["passed"], 1);
    assert_eq!(report["coverage"]["in_scope"], 1);
    let vectors = report["capabilities"][0]["vectors"].as_array().unwrap();
    assert_eq!(vectors.len(), 2);
    assert!(vectors.iter().all(|vector| vector["outcome"] == "passed"));
    assert!(vectors.iter().any(|vector| {
        vector["id"] == "V1-TOOL-004-refusal-format-invalid-syntax"
            && vector["expected"] == refusal["expected"]
    }));
}

/// FR-353-AC-3: a caller-selected passing capability is qualified under its
/// named scope, without claiming complete-v1; FR-567 still gates the same run
/// on the lifecycle matrix and linked-backend parity part.
#[test]
#[trace("TC-881", "FR-353-AC-3")]
fn qualify_scoped_passing_capability_keeps_all_gate_parts() {
    let temp = tempfile::tempdir().unwrap();
    let corpus = copy_fixture(&temp);
    let corpus_file = corpus.join("complete-v1.json");
    let mut value: Value = serde_json::from_slice(&fs::read(&corpus_file).unwrap()).unwrap();

    // TC-880 step 2's control corpus: retain the published passing formatter
    // vector, and add an actual typed refusal. The checked-in ill-typed source
    // returns ill_typed/type-mismatch; changing only its expected cause makes
    // the second capability fail as TC-880 specifies.
    let refusal_source = corpus.join("inputs/refusal.native");
    fs::write(
        &refusal_source,
        include_bytes!("../../fsl-conformance/cases/some-ill-typed.native"),
    )
    .unwrap();
    let mut refusal_coverage = value["coverage"]["primary"][0].clone();
    refusal_coverage["capability_id"] = Value::String("V1-SRC-003".into());
    refusal_coverage["applicability"]["consumer_types"] = serde_json::json!(["language"]);
    value["coverage"]["primary"]
        .as_array_mut()
        .unwrap()
        .push(refusal_coverage);
    let refusal_rollup = serde_json::json!({
        "consumer_type": "language",
        "capability_ids": ["V1-SRC-003"]
    });
    value["coverage"]["consumer_rollups"]
        .as_array_mut()
        .unwrap()
        .push(refusal_rollup);
    let published_corpus = filament_specification::published_file(
        "proposals/conformance-corpus-v1/fixtures/complete-v1.json",
    )
    .expect("the pinned corpus is available");
    let published_corpus: Value = serde_json::from_slice(published_corpus).unwrap();
    let positive = published_corpus["vectors"]
        .as_array()
        .unwrap()
        .iter()
        .find(|vector| vector["id"] == "V1-SRC-003-positive")
        .expect("the pinned corpus has a positive source vector")
        .clone();
    let positive_source = filament_specification::published_file(
        "proposals/conformance-corpus-v1/fixtures/inputs/src-003-positive.native",
    )
    .expect("the positive source is available");
    fs::write(
        corpus.join("inputs/src-003-positive.native"),
        positive_source,
    )
    .unwrap();
    value["vectors"].as_array_mut().unwrap().push(positive);
    value["vectors"]
        .as_array_mut()
        .unwrap()
        .push(serde_json::json!({
            "id": "V1-SRC-003-ill-typed-refusal",
            "capability_id": "V1-SRC-003",
            "class": "refusal",
            "subject": {"consumer_type": "language", "operation": "compile"},
            "applicability": {"consumer_types": ["language"]},
            "input": {"files": [{"kind": "source", "path": "inputs/refusal.native"}]},
            "expected": {
                "disposition": "refusal",
                "code": "ill_typed",
                "cause": "type-mismatch"
            }
        }));
    write_canonical(&corpus_file, &value);

    let passing = run(&["qualify", "--corpus", corpus.to_str().unwrap()]);
    assert_eq!(
        passing.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        utf8(&passing.stdout),
        utf8(&passing.stderr)
    );
    let mut value: Value = serde_json::from_slice(&fs::read(&corpus_file).unwrap()).unwrap();
    let refusal = value["vectors"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|vector| vector["id"] == "V1-SRC-003-ill-typed-refusal")
        .expect("the synthetic source refusal remains in the corpus");
    refusal["expected"]["cause"] = Value::String("unit-mismatch".into());
    write_canonical(&corpus_file, &value);

    let control = run(&["qualify", "--corpus", corpus.to_str().unwrap()]);
    assert_eq!(control.status.code(), Some(1), "{}", utf8(&control.stderr));
    let control_report: Value = serde_json::from_slice(&control.stdout).expect("JSON report");
    assert_eq!(control_report["verdict"], "not-qualified");
    assert_eq!(
        control_report["scope"],
        serde_json::json!(["V1-SRC-003", "V1-TOOL-004"])
    );
    assert_eq!(control_report["capabilities"][0]["outcome"], "failed");

    let output = run(&[
        "qualify",
        "--corpus",
        corpus.to_str().unwrap(),
        "--capability",
        "V1-TOOL-004",
    ]);

    assert_eq!(output.status.code(), Some(0), "{}", utf8(&output.stderr));
    let report: Value = serde_json::from_slice(&output.stdout).expect("JSON report");
    assert_eq!(report["verdict"], "qualified");
    assert_eq!(report["scope"], serde_json::json!(["V1-TOOL-004"]));
    assert!(report["qualification"].is_null());
    assert!(!utf8(&output.stdout).contains("complete-v1"));
    let parts = report["parts"].as_array().expect("the gate parts");
    let lifecycle = parts
        .iter()
        .find(|part| part["part"] == "lifecycle-matrix")
        .expect("the lifecycle matrix remains in the verdict");
    let parity = parts
        .iter()
        .find(|part| part["part"] == "parity")
        .expect("backend parity remains in the verdict");
    assert_eq!(lifecycle["result"], "passed");
    assert_eq!(parity["result"], "passed");
}

#[test]
#[trace("TC-875", "FR-350-AC-1")]
fn qualify_compiles_a_language_vector_through_the_public_entry_point() {
    let temp = tempfile::tempdir().unwrap();
    let corpus = copy_fixture(&temp);
    let source_path = corpus.join("inputs/native.native");
    let source_bytes = fs::read(&source_path).unwrap();
    let identity = fsl_foundation::SourceIdentity::new("agent-ix", "inputs/native.native");
    let compiled = fsl_replay::compile_package(
        fsl_replay::CompileUnit {
            source: identity,
            package_name: "qualification".to_owned(),
            path: "inputs/native.native",
            bytes: &source_bytes,
        },
        std::iter::empty::<&[u8]>(),
        &fsl_replay::DependencyInput::default(),
        fsl_replay::StageLimits::default(),
        fsl_replay::ReplayLimits::default(),
    )
    .expect("the compile fixture is admitted");
    let package: Value = serde_json::from_slice(compiled.bytes()).unwrap();
    let mut value: Value =
        serde_json::from_slice(&fs::read(corpus.join("complete-v1.json")).unwrap()).unwrap();
    value["coverage"]["primary"][0]["applicability"]["consumer_types"] =
        serde_json::json!(["language"]);
    value["vectors"][0]["applicability"]["consumer_types"] = serde_json::json!(["language"]);
    value["vectors"][0]["subject"]["consumer_type"] = Value::String("language".into());
    value["vectors"][0]["subject"]["operation"] = Value::String("compile".into());
    value["vectors"][0]["expected"]["value"] = package;
    write_canonical(&corpus.join("complete-v1.json"), &value);

    let output = run(&["qualify", "--corpus", corpus.to_str().unwrap()]);

    assert_eq!(output.status.code(), Some(0), "{}", utf8(&output.stderr));
    let report: Value = serde_json::from_slice(&output.stdout).expect("JSON report");
    assert_eq!(report["counts"]["passed"], 1);
    assert_eq!(report["capabilities"][0]["outcome"], "passed");
}

#[test]
#[trace("TC-881", "FR-353-AC-4")]
fn qualify_refuses_a_schema_invalid_corpus_before_execution() {
    let temp = tempfile::tempdir().unwrap();
    let corpus = copy_fixture(&temp);
    let corpus_file = corpus.join("complete-v1.json");
    let mut value: Value = serde_json::from_slice(&fs::read(&corpus_file).unwrap()).unwrap();
    value["vectors"][0]
        .as_object_mut()
        .unwrap()
        .remove("expected");
    fs::write(&corpus_file, serde_json::to_vec(&value).unwrap()).unwrap();

    let output = run(&["qualify", "--corpus", corpus.to_str().unwrap()]);

    assert_eq!(output.status.code(), Some(2));
    assert!(
        output.stdout.is_empty(),
        "a refusal has no verdict or report"
    );
    assert!(utf8(&output.stderr).contains("expected"));
}

#[test]
#[trace("TC-881", "FR-353-AC-5")]
fn qualify_empty_default_scope_refusal_names_cause_and_resolved_scope() {
    for kind in [
        EmptyScopeCorpus::MonitorOnly,
        EmptyScopeCorpus::LanguageWithUnknownProfile,
        EmptyScopeCorpus::Mixed,
    ] {
        let temp = tempfile::tempdir().unwrap();
        let corpus = write_empty_scope_corpus(&temp, kind);
        for text_mode in [false, true] {
            let mut arguments = vec!["qualify", "--corpus", corpus.to_str().unwrap()];
            if text_mode {
                arguments.push("--text");
            }
            let output = run(&arguments);

            assert_eq!(output.status.code(), Some(2), "{}", utf8(&output.stderr));
            assert!(
                output.stdout.is_empty(),
                "a refusal has no verdict or report"
            );
            assert!(
                utf8(&output.stderr).contains("empty-scope"),
                "{}",
                utf8(&output.stderr)
            );
            assert!(
                utf8(&output.stderr).contains("resolved-scope"),
                "{}",
                utf8(&output.stderr)
            );
        }
    }
}

#[test]
#[trace("TC-876", "FR-350-AC-4", "FR-353-AC-2")]
fn missing_vector_input_is_reported_as_tool_failure_and_exit_one() {
    let temp = tempfile::tempdir().unwrap();
    let corpus = copy_fixture(&temp);
    let corpus_file = corpus.join("complete-v1.json");
    let mut value: Value = serde_json::from_slice(&fs::read(&corpus_file).unwrap()).unwrap();
    value["vectors"][0]["input"]["files"][0]["path"] =
        Value::String("inputs/missing.native".into());
    write_canonical(&corpus_file, &value);

    let output = run(&["qualify", "--corpus", corpus.to_str().unwrap()]);

    assert_eq!(output.status.code(), Some(1));
    let report: Value = serde_json::from_slice(&output.stdout).expect("completed report");
    assert_eq!(report["verdict"], "not-qualified");
    assert_eq!(report["counts"]["tool-failure"], 1);
    assert_eq!(report["capabilities"][0]["outcome"], "tool-failure");
    assert_eq!(
        report["capabilities"][0]["vectors"][0]["outcome"],
        "tool-failure"
    );
}

#[test]
#[trace("TC-881", "FR-353-AC-4")]
fn duplicate_object_keys_refuse_before_a_report() {
    let temp = tempfile::tempdir().unwrap();
    let corpus = copy_fixture(&temp);
    let corpus_file = corpus.join("complete-v1.json");
    let bytes = fs::read(&corpus_file).unwrap();
    let source = String::from_utf8(bytes).unwrap();
    let duplicate = source.replacen(
        "\"contract_version\":",
        "\"contract_version\":\"filament.conformance-corpus/v1\",\"contract_version\":",
        1,
    );
    fs::write(&corpus_file, duplicate).unwrap();

    let output = run(&["qualify", "--corpus", corpus.to_str().unwrap()]);

    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert!(utf8(&output.stderr).contains("duplicate object key contract_version"));
}
