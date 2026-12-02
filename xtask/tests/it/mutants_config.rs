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
fn selected_output(value: &toml::Value, action: &str) -> Result<String, String> {
    let directory = tempfile::tempdir().expect("temporary mutation config");
    let path = directory.path().join("mutants.toml");
    fs::write(&path, toml::to_string(value).expect("serialize config")).expect("write config");
    let output = Command::new("cargo-mutants")
        .current_dir(workspace())
        .args(["mutants", "--config"])
        .arg(path)
        .args(["-p", "fsl-eval", "-p", "fsl-semantics", "-p", "fsl-cst"])
        .arg(action)
        .output()
        .expect("install cargo-mutants 27.1 or newer to check its configuration");
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    Ok(String::from_utf8(output.stdout).expect("UTF-8 mutation listing"))
}

fn matched_files(value: &toml::Value) -> Result<Vec<String>, String> {
    let files: Vec<String> = selected_output(value, "--list-files")?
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
    let arguments: Vec<&str> = recipe.split_whitespace().collect();
    assert!(
        arguments
            .windows(2)
            .any(|pair| pair == ["--jobserver-tasks", "4"]),
        "external jobserver must cap build concurrency: {recipe}"
    );
    assert_eq!(strings(&value, "additional_cargo_args"), ["-j", "4"]);
    assert_eq!(
        strings(&value, "additional_cargo_test_args"),
        ["--", "--test-threads=4"]
    );
    for package in strings(&value, "test_package") {
        assert!(
            recipe.contains(&format!("-p {package}")),
            "mutation scope missing {package}: {recipe}"
        );
    }
}

#[test]
fn mutation_selection_excludes_inline_tests_and_retains_implementation() {
    let listing = selected_output(&config(), "--list").expect("list configured mutants");
    for line in listing.lines() {
        // Mutant descriptions put the qualified function after `replace`
        // or `in`. Check namespace segments independently of the config regex.
        for word in line.split_whitespace() {
            let Some((namespace, _function)) = word.rsplit_once("::") else {
                continue;
            };
            for segment in namespace.split("::") {
                assert!(
                    segment != "tests" && !segment.ends_with("_tests"),
                    "inline test selected for mutation: {line}"
                );
            }
        }
    }
    for path in [
        "fsl-eval/src/value/",
        "fsl-semantics/src/check/",
        "fsl-cst/src/parser.rs:",
        "fsl-cst/src/grammar.rs:",
    ] {
        assert!(
            listing.lines().any(|line| line.starts_with(path)),
            "no implementation mutants under {path}"
        );
    }
    for function in ["present_slots", "Significant::names"] {
        assert!(
            listing.contains(&format!("replace {function} ->")),
            "implementation mutation missing: {function}"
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
