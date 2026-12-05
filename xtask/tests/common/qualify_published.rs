// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared helpers: a scratch copy of the corpus the standard publishes, and a
//! run of the `xtask qualify` binary over it.

#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;
use tempfile::TempDir;

pub fn copy_directory(from: &Path, to: &Path) {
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

/// A writable copy of the published corpus directory.
pub fn published_corpus_copy() -> TempDir {
    let fspec = xtask::published_fspec::directory("proposals/");
    let corpus = tempfile::tempdir().unwrap();
    copy_directory(
        &fspec
            .path()
            .join("proposals/conformance-corpus-v1/fixtures"),
        corpus.path(),
    );
    corpus
}

pub fn corpus_document(corpus: &Path) -> (PathBuf, Value) {
    let path = corpus.join("complete-v1.json");
    let value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    (path, value)
}

pub fn write_document(path: &Path, value: &Value) {
    fs::write(path, serde_json_canonicalizer::to_vec(value).unwrap()).unwrap();
}

pub fn qualify(arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_xtask"))
        .arg("qualify")
        .args(arguments)
        .output()
        .expect("xtask starts")
}

pub fn report(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "a JSON report: {error}; stdout={} stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}
