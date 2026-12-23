// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4233: every primary capability requires a `positive` and a `refusal`
//! vector; a missing class settles `unexecuted` with gap code
//! `missing-required-vector` (FSpec-FR-311-AC-5, FSpec-FR-336-AC-18, FR-350-AC-48).

use std::ffi::OsString;
use std::fs;
use std::path::Path;

use ix_trace_rs::trace;
use serde_json::Value;
use tempfile::TempDir;

fn published_corpus() -> (TempDir, TempDir) {
    let fspec = xtask::published_fspec::directory("proposals/");
    let corpus = tempfile::tempdir().unwrap();
    let source = fspec
        .path()
        .join("proposals/conformance-corpus-v1/fixtures");
    copy_directory(&source, corpus.path());
    (fspec, corpus)
}

fn copy_directory(from: &Path, to: &Path) {
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            fs::create_dir_all(&target).unwrap();
            copy_directory(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

fn remove_vector(corpus: &Path, vector_id: &str) {
    let path = corpus.join("complete-v1.json");
    let mut value: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let vectors = value["vectors"].as_array_mut().unwrap();
    let before = vectors.len();
    vectors.retain(|vector| vector["id"] != vector_id);
    assert_eq!(vectors.len(), before - 1, "{vector_id} is in the fixture");
    fs::write(path, serde_json_canonicalizer::to_vec(&value).unwrap()).unwrap();
}

/// A host with the production analyze route and no negotiation: the fixture's
/// analyze vectors carry no claim items.
struct Host;

struct Refuse;

impl fsl_analyze::analyze::document::Negotiate for Refuse {
    fn negotiate(
        &mut self,
        _item: &fsl_analyze::analyze::ClaimItem,
        _candidates: &fsl_route::CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        Ok((fsl_route::routing::RouteDisposition::InvalidRequest, None))
    }
}

impl fsl_qualification::qualify::NativeAnalysis for Host {
    fn classify_expected(
        &self,
        _subject: &fsl_qualification::qualification::Subject,
        _expected: &fsl_qualification::qualification::Expected,
    ) -> Option<bool> {
        Some(false)
    }

    fn analyze(
        &self,
        path: &Path,
        limits: fsl_command::command::RunLimits,
        caller: &fsl_command::command::CommandLimits,
        cancel: &fsl_replay::Cancel,
    ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
        fsl_command::command::analyze_with_providers_and_limits(
            path,
            limits,
            caller,
            &mut Refuse,
            Vec::new(),
            &fsl_analyze::provider::ProviderOptions::default(),
            cancel,
        )
    }

    fn run_specialized(
        &self,
        _path: &Path,
        _limits: fsl_command::command::RunLimits,
        _overrides: &fsl_command::command::RequestOverrides<'_>,
        _cancel: &fsl_replay::Cancel,
    ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
        unreachable!("no library subject selects a specialized run")
    }
}

fn qualify(fspec: &Path, corpus: &Path, capabilities: &[&str]) -> Value {
    let mut operands = vec![OsString::from("--corpus"), corpus.as_os_str().to_owned()];
    for capability in capabilities {
        operands.push("--capability".into());
        operands.push((*capability).into());
    }
    let execution = fsl_qualification::qualify::execute_with_analysis(
        &fsl_qualification::qualify::QualifyInputs {
            cancel: None,
            fspec: fspec.to_path_buf(),
            operands,
            #[cfg(feature = "test-support")]
            matrix: None,
            #[cfg(feature = "test-support")]
            parity: None,
            #[cfg(feature = "test-support")]
            parity_count: Some(8),
            #[cfg(not(feature = "test-support"))]
            _marker: std::marker::PhantomData,
        },
        Some(&Host),
    )
    .expect("the corpus is valid");
    serde_json::from_str(&execution.outcome.stdout).unwrap()
}

fn row<'a>(report: &'a Value, id: &str) -> &'a Value {
    report["capabilities"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["capability_id"] == id)
        .unwrap_or_else(|| panic!("{id} is reported"))
}

#[test]
#[trace("FR-350-AC-48", "FSpec-FR-311-AC-5", "FSpec-FR-336-AC-18")]
fn published_tool_010_has_no_missing_refusal_gap() {
    let (fspec, corpus) = published_corpus();
    let report = qualify(fspec.path(), corpus.path(), &["V1-TOOL-010"]);
    let capability = row(&report, "V1-TOOL-010");
    assert!(capability.get("gaps").is_none(), "{report}");
}

#[test]
#[trace("FR-350-AC-48", "FSpec-FR-311-AC-5", "FSpec-FR-336-AC-18")]
fn a_missing_published_refusal_vector_reports_its_gap() {
    let (fspec, corpus) = published_corpus();
    remove_vector(corpus.path(), "V1-TOOL-010-refusal-generate-empty-items");
    let report = qualify(fspec.path(), corpus.path(), &["V1-TOOL-010"]);
    let capability = row(&report, "V1-TOOL-010");
    assert_eq!(
        capability["gaps"],
        serde_json::json!([
            {"capability":"V1-TOOL-010", "class":"refusal", "code":"missing-required-vector"}
        ]),
        "{report}"
    );
    assert_eq!(capability["outcome"], "failed", "{report}");
}

#[test]
#[trace("FR-350-AC-48", "FSpec-FR-311-AC-5", "FSpec-FR-336-AC-18")]
fn an_authored_vector_that_is_not_executed_is_not_a_missing_class() {
    let (fspec, corpus) = published_corpus();
    let mut value: Value =
        serde_json::from_slice(&fs::read(corpus.path().join("complete-v1.json")).unwrap()).unwrap();
    let mut refusal = value["vectors"]
        .as_array()
        .unwrap()
        .iter()
        .find(|vector| vector["id"] == "V1-TOOL-002-refusal-prove-wrong-wire")
        .unwrap()
        .clone();
    refusal["id"] = "V1-TOOL-010-refusal-generate-unexecuted".into();
    refusal["capability_id"] = "V1-TOOL-010".into();
    refusal["subject"]["operation"] = "generate".into();
    value["vectors"].as_array_mut().unwrap().push(refusal);
    fs::write(
        corpus.path().join("complete-v1.json"),
        serde_json_canonicalizer::to_vec(&value).unwrap(),
    )
    .unwrap();
    let report = qualify(fspec.path(), corpus.path(), &["V1-TOOL-010"]);
    let capability = row(&report, "V1-TOOL-010");
    assert!(capability.get("gaps").is_none(), "{report}");
    let refusal = &capability["vector_counts"]["refusal"];
    assert_eq!(refusal["selected"], 0, "{report}");
    assert_eq!(refusal["executed"], 0, "{report}");
    assert_eq!(refusal["unexecuted"], 0, "{report}");
    assert!(
        capability["vectors"]
            .as_array()
            .unwrap()
            .iter()
            .all(|vector| vector["id"] != "V1-TOOL-010-refusal-generate-unexecuted"),
        "the out-of-scope generate vector is not executed: {report}"
    );
}

#[test]
#[trace("FR-350-AC-48", "FSpec-FR-311-AC-5", "FSpec-FR-311-AC-6")]
fn a_primary_row_with_no_vectors_reports_both_class_gaps() {
    let (fspec, corpus) = published_corpus();
    remove_vector(corpus.path(), "V1-SRC-001-positive");
    remove_vector(corpus.path(), "V1-SRC-001-refusal");
    let report = qualify(fspec.path(), corpus.path(), &["V1-SRC-001"]);
    let capability = row(&report, "V1-SRC-001");
    assert_eq!(capability["outcome"], "uncovered", "{report}");
    assert_eq!(capability["gaps"].as_array().unwrap().len(), 2, "{report}");
}

#[test]
#[trace("FR-350-AC-48", "FSpec-FR-311-AC-6")]
fn text_output_prints_the_gap() {
    let (fspec, corpus) = published_corpus();
    remove_vector(corpus.path(), "V1-SRC-001-positive");
    let execution = fsl_qualification::qualify::execute_with_analysis(
        &fsl_qualification::qualify::QualifyInputs {
            cancel: None,
            fspec: fspec.path().to_path_buf(),
            operands: vec![
                "--corpus".into(),
                corpus.path().as_os_str().to_owned(),
                "--capability".into(),
                "V1-SRC-001".into(),
                "--text".into(),
            ],
            #[cfg(feature = "test-support")]
            matrix: None,
            #[cfg(feature = "test-support")]
            parity: None,
            #[cfg(feature = "test-support")]
            parity_count: Some(8),
            #[cfg(not(feature = "test-support"))]
            _marker: std::marker::PhantomData,
        },
        Some(&Host),
    )
    .expect("the corpus is valid");
    assert!(
        execution
            .outcome
            .stdout
            .contains("gap V1-SRC-001 positive: missing-required-vector"),
        "{}",
        execution.outcome.stdout
    );
}

#[test]
#[trace("FR-350-AC-48", "FSpec-FR-311-AC-5", "FSpec-FR-336-AC-18")]
fn missing_positive_vector_settles_the_gap_not_passed() {
    let (fspec, corpus) = published_corpus();
    remove_vector(corpus.path(), "V1-SRC-001-positive");
    let report = qualify(fspec.path(), corpus.path(), &["V1-SRC-001"]);
    let capability = row(&report, "V1-SRC-001");
    assert_ne!(capability["outcome"], "passed", "{report}");
    assert_eq!(capability["outcome"], "incomplete", "{report}");
    assert_eq!(
        capability["gaps"],
        serde_json::json!([{"capability": "V1-SRC-001", "class": "positive", "code": "missing-required-vector"}]),
        "{report}"
    );
    let counts = &capability["vector_counts"]["positive"];
    assert_eq!(counts["selected"], 0, "{report}");
    assert_eq!(counts["unexecuted"], 0, "{report}");
    assert_eq!(report["verdict"], "not-qualified");
}

#[test]
#[trace("FR-350-AC-48", "FSpec-FR-311-AC-5", "FSpec-FR-336-AC-18")]
fn missing_refusal_vector_settles_the_gap_not_passed() {
    let (fspec, corpus) = published_corpus();
    remove_vector(corpus.path(), "V1-SRC-001-refusal");
    let report = qualify(fspec.path(), corpus.path(), &["V1-SRC-001"]);
    let capability = row(&report, "V1-SRC-001");
    assert_eq!(capability["outcome"], "incomplete", "{report}");
    assert_eq!(
        capability["gaps"],
        serde_json::json!([{"capability": "V1-SRC-001", "class": "refusal", "code": "missing-required-vector"}]),
        "{report}"
    );
}
