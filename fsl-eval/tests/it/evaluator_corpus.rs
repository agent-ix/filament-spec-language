// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-402 corpus-boundary and FR-406 clause-entry acceptance finders.

use std::fs::{self, File};
use std::io;
use std::path::{Path, PathBuf};

use ix_trace_rs::{implements, trace};

/// Resolves the required bundle file without parsing it. The FSL harness must
/// not silently treat an absent corpus as an empty corpus; parsing remains the
/// responsibility of `filament-eval-corpus` in the filament-eval repository.
#[implements("FR-402-AC-4")]
fn require_cases_file(root: &Path) -> io::Result<PathBuf> {
    let path = root.join("cases.jsonl");
    let metadata = fs::metadata(&path)?;
    if !metadata.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "required cases.jsonl is not a file",
        ));
    }
    File::open(&path).map(|_| path)
}

/// FR-402-AC-4: an absent required corpus is an explicit error at the FSL
/// harness boundary, not an empty corpus or a skipped test.
#[trace("FR-402-AC-4")]
#[test]
fn a_missing_corpus_fails_the_test() {
    let empty_root = tempfile::tempdir().expect("temporary corpus root");
    let error = require_cases_file(empty_root.path())
        .expect_err("a required corpus file cannot silently disappear");
    assert_eq!(error.kind(), io::ErrorKind::NotFound);
}

/// FR-406-AC-2: compare every FSL-owned corpus case through the real std
/// reference and the no_std clause entry after IR-590 and the FR-406 entry
/// are available.
#[trace("FR-406-AC-2")]
#[test]
#[ignore = "QSL-2064: needs IR-590's no_std evaluator and the FR-406 clause entry"]
fn clause_entry_matches_the_reference_evaluator() {
    panic!("QSL-2064: implement after IR-590 provides the FR-406 clause entry");
}
