// SPDX-License-Identifier: AGPL-3.0-or-later
//! Production accounting meters keep fixed-size state.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::{Command, Output};

use ix_trace_rs::trace;
use serde_json::Value;

fn succeeded(output: &Output, operation: &str) {
    assert!(
        output.status.success(),
        "{operation}: {}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

/// Build only the production library's default feature closure. The outer
/// xtask test links dev-dependencies that enable meter charge logs, so its
/// own types cannot establish the production layout, even without xtask's
/// `test-support` feature. Compile the assertions against Cargo's actual
/// production artifact instead.
#[test]
#[trace("NFR-012-M-10")]
fn production_accounting_meters_have_no_per_charge_heap_state() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root");
    let build = Command::new(env!("CARGO"))
        .current_dir(root)
        .args([
            "build",
            "--locked",
            "--offline",
            "--package",
            "fsl-semantics",
            "--lib",
            "--message-format=json",
        ])
        .output()
        .expect("build the production default-feature library");
    succeeded(&build, "build production meters");
    let messages: Vec<Value> = String::from_utf8_lossy(&build.stdout)
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .collect();
    let artifacts: Vec<&Value> = messages
        .iter()
        .filter(|message| message["reason"] == "compiler-artifact")
        .collect();
    let mut dependency_directories = BTreeSet::new();
    for artifact in &artifacts {
        let library = artifact["target"]["crate_types"]
            .as_array()
            .expect("artifact crate types")
            .iter()
            .any(|kind| {
                matches!(
                    kind.as_str(),
                    Some("lib" | "rlib" | "dylib" | "cdylib" | "staticlib" | "proc-macro")
                )
            });
        if !library {
            continue;
        }
        let filenames = artifact["filenames"]
            .as_array()
            .expect("artifact filenames");
        assert!(
            !filenames.is_empty(),
            "a library artifact has no files: {artifact}"
        );
        for filename in filenames {
            let path = root.join(filename.as_str().expect("artifact filename"));
            assert!(
                path.is_file(),
                "missing production artifact: {}",
                path.display()
            );
            dependency_directories.insert(path.parent().expect("artifact directory").to_path_buf());
        }
    }
    assert!(
        !dependency_directories.is_empty(),
        "production library dependency directories"
    );
    for name in ["fsl_semantics", "fsl_semantics_model"] {
        let artifact = artifacts
            .iter()
            .find(|message| message["target"]["name"] == name)
            .unwrap_or_else(|| panic!("production artifact for {name}"));
        let features = artifact["features"].as_array().expect("artifact features");
        assert!(
            !features.iter().any(|feature| feature == "test-support"),
            "{name} production control enables test-support: {features:?}"
        );
        assert_eq!(artifact["profile"]["test"], false);
    }
    let library = artifacts
        .iter()
        .find(|message| message["target"]["name"] == "fsl_semantics")
        .and_then(|message| message["filenames"].as_array())
        .and_then(|files| {
            files.iter().filter_map(Value::as_str).find(|file| {
                Path::new(file)
                    .extension()
                    .is_some_and(|extension| extension == "rlib")
            })
        })
        .expect("production semantics rlib");
    let directory = tempfile::tempdir().expect("meter assertion source");
    let source = directory.path().join("meters.rs");
    std::fs::write(
        &source,
        r#"use fsl_semantics::model::accounting::{ModelNormalizationLimits, NormalizationMeter};
use fsl_semantics::model::population::{AdmissionMeter, PopulationAdmissionLimits};
fn main() {
    assert!(!std::mem::needs_drop::<AdmissionMeter>());
    let normalization = NormalizationMeter::new(ModelNormalizationLimits::default());
    let admission = AdmissionMeter::new(PopulationAdmissionLimits::default());
    assert_eq!(normalization.admission_count(), 0);
    assert_eq!(admission.admission_count(), 0);
    assert!(std::mem::size_of_val(&normalization) < 256);
    assert!(std::mem::size_of_val(&admission) < 256);
}
"#,
    )
    .expect("write production meter assertions");
    let executable = directory.path().join("meters");
    let mut compiler = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
    compiler
        .arg(&source)
        .args(["--edition=2021", "--extern"])
        .arg(format!("fsl_semantics={library}"));
    // Cargo may place each resolved library in a different output directory.
    // Use only files reported by this production build, not retained artifacts.
    for directory in dependency_directories {
        compiler
            .arg("-L")
            .arg(format!("dependency={}", directory.display()));
    }
    // Native search paths, when present, come from this same closure's actual
    // build-script output. Their link libraries are retained in crate metadata.
    let linked_paths: BTreeSet<&str> = messages
        .iter()
        .filter(|message| message["reason"] == "build-script-executed")
        .flat_map(|message| {
            message["linked_paths"]
                .as_array()
                .expect("build-script linked paths")
        })
        .map(|path| path.as_str().expect("build-script linked path"))
        .collect();
    for path in linked_paths {
        compiler.arg("-L").arg(path);
    }
    let compile = compiler
        .arg("-o")
        .arg(&executable)
        .output()
        .expect("compile production meter assertions");
    succeeded(&compile, "compile production meter assertions");
    let assertions = Command::new(executable)
        .output()
        .expect("run production meter assertions");
    succeeded(&assertions, "production meter assertions");
}
