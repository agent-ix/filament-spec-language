// SPDX-License-Identifier: AGPL-3.0-or-later
//! Production accounting meters keep fixed-size state.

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
    let artifacts: Vec<Value> = String::from_utf8_lossy(&build.stdout)
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|message| message["reason"] == "compiler-artifact")
        .collect();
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
    let compile = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
        .arg(&source)
        .args(["--edition=2021", "--extern"])
        .arg(format!("fsl_semantics={library}"))
        .arg("-L")
        .arg(format!(
            "dependency={}",
            Path::new(library)
                .parent()
                .expect("artifact directory")
                .display()
        ))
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
