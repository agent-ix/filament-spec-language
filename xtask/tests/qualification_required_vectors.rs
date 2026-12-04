// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4233: every primary capability requires a `positive` and a `refusal`
//! vector; a missing class settles `unexecuted` with gap code
//! `missing-required-vector` (FR-311-AC-5, FR-336-AC-18, FR-350-AC-48).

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

fn qualify(fspec: &Path, corpus: &Path, capability: &str) -> Value {
    let operands = vec![
        OsString::from("--corpus"),
        corpus.as_os_str().to_owned(),
        "--capability".into(),
        capability.into(),
    ];
    let execution = xtask::qualify::execute_with_analysis(
        &xtask::qualify::QualifyInputs {
            fspec: fspec.to_path_buf(),
            operands,
            matrix: None,
            parity: None,
            parity_count: Some(8),
        },
        None,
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
#[trace("FR-350-AC-48", "FR-311-AC-5", "FR-336-AC-18")]
fn unmodified_fixture_has_no_required_vector_gap() {
    let (fspec, corpus) = published_corpus();
    let report = qualify(fspec.path(), corpus.path(), "V1-SRC-001");
    let capability = row(&report, "V1-SRC-001");
    assert_eq!(capability["outcome"], "passed", "{report}");
    assert!(capability.get("gaps").is_none(), "{report}");
}

#[test]
#[trace("FR-350-AC-48", "FR-311-AC-5", "FR-336-AC-18")]
fn missing_positive_vector_settles_the_gap_not_passed() {
    let (fspec, corpus) = published_corpus();
    remove_vector(corpus.path(), "V1-SRC-001-positive");
    let report = qualify(fspec.path(), corpus.path(), "V1-SRC-001");
    let capability = row(&report, "V1-SRC-001");
    assert_ne!(capability["outcome"], "passed", "{report}");
    assert_eq!(capability["outcome"], "incomplete", "{report}");
    assert_eq!(
        capability["gaps"],
        serde_json::json!([{"class": "positive", "code": "missing-required-vector"}]),
        "{report}"
    );
    assert_eq!(capability["vector_counts"]["positive"]["unexecuted"], 1);
    assert_eq!(report["verdict"], "not-qualified");
}

#[test]
#[trace("FR-350-AC-48", "FR-311-AC-5", "FR-336-AC-18")]
fn missing_refusal_vector_settles_the_gap_not_passed() {
    let (fspec, corpus) = published_corpus();
    remove_vector(corpus.path(), "V1-SRC-001-refusal");
    let report = qualify(fspec.path(), corpus.path(), "V1-SRC-001");
    let capability = row(&report, "V1-SRC-001");
    assert_eq!(capability["outcome"], "incomplete", "{report}");
    assert_eq!(
        capability["gaps"],
        serde_json::json!([{"class": "refusal", "code": "missing-required-vector"}]),
        "{report}"
    );
}
