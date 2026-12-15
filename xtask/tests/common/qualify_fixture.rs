// SPDX-License-Identifier: AGPL-3.0-or-later
//! A small qualify run: one published capability (V1-BACK-025, with its positive
//! and refusal vectors) only, a few generated
//! parity units and an empty replacement matrix, through the library entry.

#![allow(dead_code)]

use std::path::{Path, PathBuf};

use fsl_qualification::qualify::{self, QualifyInputs};
use serde_json::Value;
use tempfile::TempDir;

/// The capability the fixture keeps.
pub const CAPABILITY: &str = "V1-BACK-025";

/// The pinned FSpec view and a writable copy of the formatter-only corpus.
pub struct Fixture {
    pub fspec: TempDir,
    pub corpus: TempDir,
}

pub fn fixture() -> Fixture {
    let fspec = xtask::published_fspec::directory("proposals/");
    let corpus = tempfile::tempdir().unwrap();
    copy_directory(
        &fspec
            .path()
            .join("proposals/conformance-corpus-v1/fixtures"),
        corpus.path(),
    );
    retain_export_capability(corpus.path());
    Fixture { fspec, corpus }
}

/// Keeps the capability, its vectors and its rollup rows; results are cleared.
fn retain_export_capability(corpus: &Path) {
    let path = corpus.join("complete-v1.json");
    let mut value: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let keep = |row: &Value, key: &str| row[key] == CAPABILITY;
    value["vectors"]
        .as_array_mut()
        .unwrap()
        .retain(|vector| keep(vector, "capability_id"));
    value["coverage"]["primary"]
        .as_array_mut()
        .unwrap()
        .retain(|row| keep(row, "capability_id"));
    value["coverage"]["consumer_rollups"] =
        serde_json::json!([{"consumer_type": "language", "capability_ids": [CAPABILITY]}]);
    value["coverage"]["criteria_rollups"] = serde_json::json!([]);
    value["results"] = serde_json::json!([]);
    std::fs::write(path, serde_json_canonicalizer::to_vec(&value).unwrap()).unwrap();
}

fn copy_directory(from: &Path, to: &Path) {
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            std::fs::create_dir_all(&target).unwrap();
            copy_directory(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

pub fn corpus_file(fixture: &Fixture) -> PathBuf {
    fixture.corpus.path().join("complete-v1.json")
}

/// Run the gate over the fixture; returns the exit code and the JSON report.
pub fn run(fixture: &Fixture) -> (i32, Value) {
    let outcome = qualify::run(&QualifyInputs {
        cancel: None,
        fspec: fixture.fspec.path().to_path_buf(),
        operands: vec!["--corpus".into(), fixture.corpus.path().into()],
        matrix: Some(Vec::new()),
        parity: None,
        parity_count: Some(8),
    })
    .expect("the fixture corpus is valid");
    let report = serde_json::from_str(&outcome.stdout).expect("a JSON report");
    (i32::from(outcome.code), report)
}
