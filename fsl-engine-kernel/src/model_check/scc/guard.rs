// SPDX-License-Identifier: AGPL-3.0-or-later
//! A source scan that keeps the SCC kernel the one decomposition in
//! `fsl-engine-kernel/src`.
//!
//! It reports, outside the kernel's own files:
//!
//! - a word of an identifier naming a textbook routine (`tarjan`,
//!   `kosaraju`, `lowlink`), or the identifier `low_link` or `on_stack`;
//! - a function that is not a test, whose name contains `scc`, `strongly`,
//!   `condensation` or `component_groups` and is not one of the adapters in
//!   [`ADAPTERS`], so every such new name is reviewed.
//!
//! Comments are not read. It cannot see a decomposition written under neutral
//! names, one computed as a transitive closure or by mutual reachability,
//! code a macro generates, or a copy in another crate.

use std::path::{Path, PathBuf};

/// Functions that call the kernel and carry its subject in their name.
const ADAPTERS: [&str; 3] = [
    "restricted_scc",
    "restricted_scc_with_work",
    "strongly_connected",
];

/// What the scan reports in the source `text`, each as `line: name`.
fn findings(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut test = false;
    for (number, line) in text.lines().enumerate() {
        let code = line.split("//").next().unwrap_or_default().trim();
        if code.starts_with("#[test]") {
            test = true;
        }
        let words: Vec<&str> = code
            .split(|character: char| !(character.is_ascii_alphanumeric() || character == '_'))
            .filter(|word| !word.is_empty())
            .collect();
        for word in &words {
            let word = word.to_ascii_lowercase();
            let textbook = ["tarjan", "kosaraju", "lowlink"]
                .iter()
                .any(|name| word.contains(name));
            if textbook || word == "low_link" || word == "on_stack" {
                found.push(format!("{}: {word}", number + 1));
            }
        }
        for pair in words.windows(2) {
            if pair[0] != "fn" {
                continue;
            }
            let name = pair[1].to_ascii_lowercase();
            let named = ["scc", "strongly", "condensation", "component_groups"]
                .iter()
                .any(|part| name.contains(part));
            if named && !test && !ADAPTERS.contains(&name.as_str()) {
                found.push(format!("{}: fn {name}", number + 1));
            }
            test = false;
        }
    }
    found
}

fn sources(directory: &Path, into: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(directory).expect("a source directory") {
        let path = entry.expect("a source entry").path();
        if path.is_dir() {
            sources(&path, into);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            into.push(path);
        }
    }
}

#[test]
fn no_decomposition_is_written_outside_the_kernel() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let kernel = [
        root.join("model_check/scc.rs"),
        root.join("model_check/scc/guard.rs"),
    ];
    let mut files = Vec::new();
    sources(&root, &mut files);
    assert!(
        kernel.iter().all(|path| files.contains(path)),
        "the excluded files are the kernel's"
    );
    let found: Vec<String> = files
        .iter()
        .filter(|path| !kernel.contains(path))
        .flat_map(|path| {
            let text = std::fs::read_to_string(path).expect("a UTF-8 source file");
            findings(&text)
                .into_iter()
                .map(|finding| format!("{}:{finding}", path.display()))
                .collect::<Vec<_>>()
        })
        .collect();
    assert_eq!(
        found,
        Vec::<String>::new(),
        "call the kernel in model_check/scc.rs"
    );
}

#[test]
fn the_scan_reports_a_copy_and_a_new_name() {
    let tarjan = "fn walk(out: &[Vec<usize>]) {\n    let mut on_stack = vec![false; 1];\n}\n";
    assert_eq!(findings(tarjan), ["2: on_stack"]);
    assert_eq!(findings("fn tarjan() {}\n"), ["1: tarjan"]);
    assert_eq!(
        findings("pub(crate) fn restricted_scc_again() {}\n"),
        ["1: fn restricted_scc_again"]
    );
    assert_eq!(
        findings("fn condensation(outgoing: &[Vec<usize>]) {}\n"),
        ["1: fn condensation"]
    );
    assert_eq!(
        findings("fn restricted_scc() {}\n// Tarjan\n#[test]\nfn an_scc_case() {}\n"),
        Vec::<String>::new()
    );
    assert_eq!(findings("let region_stack = 1;\n"), Vec::<String>::new());
}
