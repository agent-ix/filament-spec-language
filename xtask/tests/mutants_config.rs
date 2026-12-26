// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2120: `.cargo/mutants.toml` names the current crates, every examine
//! glob reaches real source, and `make mutants` stays a manual target. The
//! ticket is developer tooling with no language requirement, so these tests
//! carry no criterion tag.

use std::fs;
use std::path::{Path, PathBuf};

use glob::Pattern;

const PACKAGES: [&str; 3] = ["fsl-eval", "fsl-semantics-check", "fsl-cst"];

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask is one level under the workspace root")
        .to_path_buf()
}

fn config() -> toml::Table {
    let text = fs::read_to_string(workspace().join(".cargo/mutants.toml"))
        .expect("read .cargo/mutants.toml");
    text.parse().expect(".cargo/mutants.toml is valid TOML")
}

fn strings<'a>(config: &'a toml::Table, key: &str) -> Vec<&'a str> {
    config
        .get(key)
        .and_then(toml::Value::as_array)
        .unwrap_or_else(|| panic!("`{key}` is an array"))
        .iter()
        .map(|entry| {
            entry
                .as_str()
                .unwrap_or_else(|| panic!("`{key}` holds strings"))
        })
        .collect()
}

/// Workspace-relative `.rs` files each glob matches; an error names every
/// glob that matches no file.
fn resolve(root: &Path, globs: &[&str]) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    let mut empty = Vec::new();
    for pattern in globs {
        let matched: Vec<PathBuf> = glob::glob(&root.join(pattern).to_string_lossy())
            .unwrap_or_else(|error| panic!("{pattern}: {error}"))
            .map(|entry| entry.expect("readable path"))
            .filter(|path| path.is_file())
            .map(|path| path.strip_prefix(root).expect("under root").to_path_buf())
            .collect();
        if matched.is_empty() {
            empty.push(*pattern);
        }
        files.extend(matched);
    }
    if empty.is_empty() {
        Ok(files)
    } else {
        Err(format!("examine globs match no file: {empty:?}"))
    }
}

/// The recipe line of the Makefile's `mutants` target.
fn mutants_recipe(makefile: &str) -> &str {
    let mut lines = makefile.lines().skip_while(|line| *line != "mutants:");
    lines.next().expect("the Makefile has a `mutants:` target");
    lines
        .next()
        .and_then(|line| line.strip_prefix('\t'))
        .expect("`mutants:` has a recipe line")
}

#[test]
fn mutants_config_names_current_packages_and_real_source() {
    let config = config();
    assert_eq!(strings(&config, "test_package"), PACKAGES);

    let root = workspace();
    let examine = strings(&config, "examine_globs");
    let files = resolve(&root, &examine).unwrap_or_else(|error| panic!("{error}"));
    for file in &files {
        assert!(
            PACKAGES.iter().any(|package| file.starts_with(package)),
            "{} is outside the mutated packages",
            file.display()
        );
    }

    // Every exclusion removes at least one examined file, so none is stale.
    for exclude in strings(&config, "exclude_globs") {
        let pattern = Pattern::new(exclude).unwrap_or_else(|error| panic!("{exclude}: {error}"));
        assert!(
            files.iter().any(|file| pattern.matches_path(file)),
            "exclude glob {exclude} matches no examined file"
        );
    }
}

#[test]
fn mutants_target_is_manual_and_caps_build_concurrency() {
    let makefile = fs::read_to_string(workspace().join("Makefile")).expect("read Makefile");
    let checks = makefile
        .lines()
        .find_map(|line| line.strip_prefix("CI_CHECKS :="))
        .expect("the Makefile has a CI_CHECKS line");
    assert!(
        !checks.split_whitespace().any(|target| target == "mutants"),
        "`mutants` must not be in CI_CHECKS"
    );

    let recipe = mutants_recipe(&makefile);
    assert!(
        recipe.starts_with("cargo mutants --config .cargo/mutants.toml "),
        "{recipe}"
    );
    let arguments: Vec<&str> = recipe.split_whitespace().collect();
    let packages: Vec<&str> = arguments
        .windows(2)
        .filter(|pair| pair[0] == "-p")
        .map(|pair| pair[1])
        .collect();
    assert_eq!(packages, strings(&config(), "test_package"));
    // FND-001: cargo-mutants hands Cargo a jobserver, and Cargo then ignores
    // `-j 4`; the task cap is what bounds the build.
    assert!(
        arguments
            .windows(2)
            .any(|pair| pair == ["--jobserver-tasks", "4"]),
        "{recipe}"
    );
}

#[test]
fn mutants_config_rejects_a_glob_matching_no_file() {
    let error = resolve(
        &workspace(),
        &[
            "fsl-cst/src/parser.rs",
            "fsl-cst/src/no_such_module/**/*.rs",
        ],
    )
    .expect_err("a glob that matches no file must fail");
    assert!(
        error.contains("fsl-cst/src/no_such_module/**/*.rs"),
        "{error}"
    );
    assert!(!error.contains("parser.rs"), "{error}");
}
