// SPDX-License-Identifier: AGPL-3.0-or-later
//! NFR-139 (TC-2024): the crates that evaluate, analyse and replay have no
//! path to an external side effect. They observe or recommend only (FSpec
//! FR-182), so their shipped source spawns no process and opens no
//! connection.

use std::fs;
use std::path::{Path, PathBuf};

use ix_trace_rs::trace;

/// The crates NFR-139 covers.
const CRATES: [&str; 16] = [
    "fsl-semantics",
    "fsl-semantics-library",
    "fsl-semantics-check",
    "fsl-package",
    "fsl-eval",
    "fsl-analyze",
    "fsl-route",
    "fsl-replay",
    "fsl-replay-base",
    "fsl-replay-spine",
    "fsl-replay-certificate-check",
    "fsl-replay-engine",
    "fsl-replay-clause",
    "fsl-replay-settle",
    "fsl-replay-outcome",
    "fsl-replay-planner",
];

/// The source fragments that reach a process, the network or an adapter.
const FORBIDDEN: [&str; 4] = ["std::process", "std::net", "Command::new", "TcpStream"];

/// Every shipped `.rs` file under `dir`: test files (`tests.rs`, anything
/// under a `tests` directory) are outside the rule.
fn shipped_sources(dir: &Path, found: &mut Vec<PathBuf>) {
    let entries = fs::read_dir(dir).unwrap_or_else(|error| panic!("{}: {error}", dir.display()));
    for entry in entries {
        let path = entry.expect("a directory entry").path();
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("");
        if path.is_dir() {
            if name != "tests" {
                shipped_sources(&path, found);
            }
        } else if name.ends_with(".rs") && name != "tests.rs" {
            found.push(path);
        }
    }
}

/// The shipped source of `krate` under `root`; none is a failure, so the scan
/// cannot pass on an empty file set.
fn covered_sources(root: &Path, krate: &str) -> Vec<PathBuf> {
    let mut sources = Vec::new();
    shipped_sources(&root.join(krate).join("src"), &mut sources);
    assert!(
        !sources.is_empty(),
        "{krate} has no shipped source: the file set is empty"
    );
    sources
}

/// NFR-139-AC-1: no shipped source file of the covered crates names a
/// process, network or connection API.
#[trace("TC-2024", "NFR-139-AC-1", "FSpec-TC-1523", "FSpec-FR-182-AC-6")]
#[test]
fn evaluation_and_analysis_crates_name_no_process_or_network_api() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut offending = Vec::new();
    for krate in CRATES {
        for path in covered_sources(root, krate) {
            let text = fs::read_to_string(&path)
                .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
            for (index, line) in text.lines().enumerate() {
                if FORBIDDEN.iter().any(|fragment| line.contains(fragment)) {
                    offending.push(format!("{}:{}: {line}", path.display(), index + 1));
                }
            }
        }
    }
    assert!(offending.is_empty(), "{offending:#?}");
}

#[test]
#[should_panic(expected = "the file set is empty")]
fn the_scan_fails_on_a_crate_with_no_shipped_source() {
    let root = tempfile::tempdir().expect("a temporary workspace");
    fs::create_dir_all(root.path().join("fsl-eval/src")).expect("an empty source directory");
    covered_sources(root.path(), "fsl-eval");
}
