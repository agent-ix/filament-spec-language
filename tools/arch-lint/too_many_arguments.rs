// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ratchet for the repository's `clippy::too_many_arguments` allows.

use std::{fs, io, path::Path};

/// Pre-change counts from QSL-4379's audit: replay 215, eval 114, analyze 88,
/// and semantics 41.
const TICKET_BASELINE: usize = 458;

/// Maximum `too_many_arguments` occurrences across the measured production trees.
/// The converted APIs reduce the measured total to 450.
const MAXIMUM_ALLOW_COUNT: usize = 450;

const CRATES: &[&str] = &[
    "fsl-replay",
    "fsl-replay-base",
    "fsl-replay-spine",
    "fsl-replay-certificate-check",
    "fsl-replay-engine",
    "fsl-replay-clause",
    "fsl-replay-settle",
    "fsl-replay-outcome",
    "fsl-replay-planner",
    "fsl-eval",
    "fsl-analyze",
    "fsl-semantics",
    "fsl-semantics-library",
    "fsl-semantics-check",
];

fn rust_source_count(root: &Path) -> io::Result<usize> {
    let mut count = 0;
    for entry in fs::read_dir(root)? {
        let entry = entry?;
        let path = entry.path();
        let file_type = entry.file_type()?;
        if file_type.is_dir() {
            count += rust_source_count(&path)?;
        } else if file_type.is_file() && path.extension().is_some_and(|ext| ext == "rs") {
            count += fs::read_to_string(path)?
                .matches("too_many_arguments")
                .count();
        }
    }
    Ok(count)
}

fn repository_allow_count(repository: &Path) -> io::Result<usize> {
    CRATES.iter().try_fold(0, |total, crate_name| {
        rust_source_count(&repository.join(crate_name).join("src")).map(|count| total + count)
    })
}

#[test]
fn too_many_arguments_allows_stay_under_the_audited_baseline() {
    let repository = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("arch-lint's parent directory is the repository root");
    // This counts each `too_many_arguments` token in `.rs` files below each
    // production `src/`, matching `rg -o 'too_many_arguments' --glob '*.rs'
    // <crate>/src | wc -l` across all replay, evaluation, analyzer and semantics roots.
    let count = repository_allow_count(repository).expect("scan the production source trees");

    const { assert!(MAXIMUM_ALLOW_COUNT < TICKET_BASELINE) };
    assert!(
        count <= MAXIMUM_ALLOW_COUNT,
        "found {count} too_many_arguments occurrences; maximum is {MAXIMUM_ALLOW_COUNT} (pre-change baseline {TICKET_BASELINE})"
    );
}
