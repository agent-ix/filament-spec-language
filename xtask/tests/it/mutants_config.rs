// SPDX-License-Identifier: AGPL-3.0-or-later
//! Developer-tool configuration checks. Provenance: QSL-2120 (no language requirement).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask is below workspace")
        .to_owned()
}

fn config() -> toml::Value {
    fs::read_to_string(workspace().join(".cargo/mutants.toml"))
        .expect("read mutation config")
        .parse()
        .expect("parse mutation config")
}

fn strings<'a>(value: &'a toml::Value, key: &str) -> Vec<&'a str> {
    value[key]
        .as_array()
        .expect("config array")
        .iter()
        .map(|entry| entry.as_str().expect("config string"))
        .collect()
}

// Ask the installed tool to interpret globs rather than implementing its matcher.
fn matched_files(value: &toml::Value) -> Result<Vec<String>, String> {
    let directory = tempfile::tempdir().expect("temporary mutation config");
    let path = directory.path().join("mutants.toml");
    fs::write(&path, toml::to_string(value).expect("serialize config")).expect("write config");
    let output = Command::new("cargo-mutants")
        .current_dir(workspace())
        .args(["mutants", "--config"])
        .arg(path)
        .args([
            "-p",
            "fsl-eval",
            "-p",
            "fsl-semantics",
            "-p",
            "fsl-cst",
            "--list-files",
        ])
        .output()
        .expect("install cargo-mutants 27.1 or newer to check its configuration");
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    let files: Vec<String> = String::from_utf8(output.stdout)
        .expect("UTF-8 file names")
        .lines()
        .filter(|line| line.ends_with(".rs"))
        .map(str::to_owned)
        .collect();
    if files.is_empty() {
        return Err(format!(
            "no source files match {:?}",
            strings(value, "examine_globs")
        ));
    }
    Ok(files)
}

#[test]
fn mutation_config_covers_real_source_and_stays_manual() {
    let value = config();
    assert_eq!(
        strings(&value, "test_package"),
        ["fsl-eval", "fsl-semantics", "fsl-cst"]
    );
    assert_eq!(
        strings(&value, "examine_globs"),
        [
            "fsl-eval/src/value/**/*.rs",
            "fsl-semantics/src/check/**/*.rs",
            "fsl-cst/src/parser.rs",
            "fsl-cst/src/grammar.rs",
        ]
    );
    for pattern in strings(&value, "examine_globs") {
        let mut one = value.clone();
        one["examine_globs"] = toml::Value::Array(vec![toml::Value::String(pattern.into())]);
        let files = matched_files(&one).unwrap_or_else(|error| panic!("{pattern}: {error}"));
        for file in files {
            assert!(workspace().join(&file).is_file(), "{file} does not exist");
            assert!(
                !file.contains("/tests/") && !file.ends_with("/tests.rs"),
                "test file selected: {file}"
            );
        }
    }
    let makefile = fs::read_to_string(workspace().join("Makefile")).expect("read Makefile");
    let checks = makefile
        .lines()
        .find_map(|line| line.strip_prefix("CI_CHECKS :="))
        .expect("CI_CHECKS");
    assert!(!checks.split_whitespace().any(|target| target == "mutants"));
    let output = Command::new("make")
        .current_dir(workspace())
        .args(["--no-print-directory", "-n", "mutants"])
        .env_remove("MAKEFLAGS")
        .env_remove("MFLAGS")
        .output()
        .expect("dry run manual target");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let recipe = String::from_utf8(output.stdout).expect("UTF-8 recipe");
    assert!(
        recipe.contains("cargo mutants --config .cargo/mutants.toml"),
        "{recipe}"
    );
    for package in strings(&value, "test_package") {
        assert!(
            recipe.contains(&format!("-p {package}")),
            "mutation scope missing {package}: {recipe}"
        );
    }
}

#[test]
fn mutation_config_rejects_a_glob_matching_no_source() {
    let mut value = config();
    value["examine_globs"] = toml::Value::Array(vec![toml::Value::String(
        "fsl-cst/src/no-such-module/**/*.rs".into(),
    )]);
    let error = matched_files(&value).expect_err("an empty mutation scope must fail validation");
    assert!(error.contains("no source files match"), "{error}");
}
