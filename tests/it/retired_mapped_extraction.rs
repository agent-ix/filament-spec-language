// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-484: the legacy mapped and root extraction API and feature are absent,
//! while the fsl-source and fsl-replay extraction owners remain available.

use crate::support::cargo_artifacts::{dependency_dirs, newest_rlib, search_arguments};
use ix_trace_rs::trace;
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).to_path_buf()
}

fn metadata() -> Value {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let output = Command::new(cargo)
        .current_dir(root())
        .args([
            "metadata",
            "--format-version",
            "1",
            "--no-deps",
            "--offline",
        ])
        .output()
        .expect("cargo metadata runs");
    assert!(
        output.status.success(),
        "cargo metadata failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).expect("cargo metadata emits JSON")
}

fn package<'a>(metadata: &'a Value, name: &str) -> &'a Value {
    metadata["packages"]
        .as_array()
        .expect("metadata lists packages")
        .iter()
        .find(|package| package["name"] == name)
        .unwrap_or_else(|| panic!("workspace package {name} is present"))
}

/// FR-490-AC-1: downstream imports of the deleted public modules and their
/// output adapter fail during Rust name resolution.
#[trace("TC-484", "FR-490-AC-1", "TC-771", "FR-287-AC-10")]
#[test]
fn retired_mapped_and_extraction_imports_fail_in_a_downstream_crate() {
    let dependencies = dependency_dirs();
    let library = newest_rlib(&dependencies, "filament_spec_language");
    let command_library = newest_rlib(&dependencies, "fsl_command");
    let temporary = tempfile::tempdir().expect("temporary downstream crate directory");
    let source = temporary.path().join("lib.rs");
    std::fs::write(
        &source,
        "use filament_spec_language::mapped;\n\
         use filament_spec_language::command as retired_command;\n\
         use filament_spec_language::formal_source as retired_formal_source;\n\
         use fsl_command::command::extraction as legacy_extraction;\n\
         use fsl_command::command::output::extraction as legacy_output;\n\
         use fsl_command::command::RunCause;\n\
         fn removed_cause() { let _ = RunCause::Extraction; }\n",
    )
    .expect("downstream probe source writes");
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let output = Command::new(rustc)
        .args([
            "--crate-name",
            "qsl_835_retired_api_probe",
            "--edition=2021",
            "--crate-type=lib",
        ])
        .arg("--extern")
        .arg(format!("filament_spec_language={}", library.display()))
        .arg("--extern")
        .arg(format!("fsl_command={}", command_library.display()))
        .args(search_arguments(&dependencies))
        .arg(&source)
        .arg("--out-dir")
        .arg(temporary.path())
        .output()
        .expect("rustc runs for the downstream probe");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "legacy imports compiled successfully"
    );
    for diagnostic in [
        "no `mapped` in the root",
        "no `command` in the root",
        "no `formal_source` in the root",
        "no `extraction` in `command`",
        "no `extraction` in `command::output`",
        "module `output` is private",
        "no variant, associated function, or constant named `Extraction`",
    ] {
        assert!(
            stderr.contains(diagnostic),
            "missing {diagnostic:?}: {stderr}"
        );
    }
}

/// FR-490-AC-2: Cargo metadata keeps extraction under its owning crates.
#[trace("TC-484", "FR-490-AC-2")]
#[test]
fn root_extraction_feature_and_dependency_are_absent_but_replay_owners_remain() {
    let metadata = metadata();
    let root = package(&metadata, "filament-spec-language");
    let source = package(&metadata, "fsl-source");
    let replay = package(&metadata, "fsl-replay");

    assert!(!root["features"]
        .as_object()
        .unwrap()
        .contains_key("filament-extraction"));
    assert!(!root["dependencies"]
        .as_array()
        .unwrap()
        .iter()
        .any(|dependency| dependency["name"] == "fsl-source"));
    assert!(source["features"]
        .as_object()
        .unwrap()
        .contains_key("filament-extraction"));
    assert!(replay["features"]
        .as_object()
        .unwrap()
        .contains_key("filament-extraction"));
}
