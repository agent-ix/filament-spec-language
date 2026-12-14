// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1052-AC-19, FR-1069-AC-2: every route that reads the certification
//! default calls the one definition in `fsl-replay-base`, and fsl-command
//! holds no function that tests the lock selections for the certified
//! assurance profile.

use ix_trace_rs::trace;
use std::path::{Path, PathBuf};

fn sources(directory: &Path, found: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(directory).expect("the source directory") {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            sources(&path, found);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            found.push(path);
        }
    }
}

#[trace("TC-3240", "FR-1052-AC-19", "FR-1069-AC-2")]
#[test]
fn every_route_reads_the_one_certification_default() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files = Vec::new();
    sources(&root, &mut files);
    let mut callers = Vec::new();
    for file in &files {
        let text = std::fs::read_to_string(file).expect("a source file");
        let name = file.strip_prefix(&root).unwrap().display().to_string();
        let is_test_module = name.ends_with("_tests.rs") || name.ends_with("/tests.rs");
        if !is_test_module {
            assert!(
                !text.contains("AssuranceProfile::Certified")
                    && !text.contains("CheckedSelectionRole::AssuranceProfile"),
                "{name} tests the lock selections for the certified profile itself"
            );
        }
        if text.contains("CertificationPolicy::for_") {
            callers.push(name);
        }
    }
    callers.sort();
    for route in [
        "command.rs",
        "command/analyze.rs",
        "command/analyze/execution.rs",
        "command/items.rs",
        "command/package_run.rs",
        "command/plan.rs",
        "command/transfer.rs",
    ] {
        assert!(
            callers.iter().any(|caller| caller == route),
            "{route} reads the default through CertificationPolicy::for_*: {callers:?}"
        );
    }
}
