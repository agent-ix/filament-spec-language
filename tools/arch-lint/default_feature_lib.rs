// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-059-AC-22: every workspace library compiles alone with default features.
//!
//! A workspace build unifies features across members, so a library whose
//! production code needs a feature that only another member enables still
//! compiles there and fails for any consumer outside the workspace. Checking
//! one package at a time (`cargo check -p <package> --lib`) resolves features
//! for that package's own dependency closure only.
//!
//! The checks build in a target directory of their own, keyed by the checked
//! workspace's root. Cargo's unit hashes for path packages do not include the
//! workspace's absolute path, so in a target directory shared with another
//! workspace (`CARGO_TARGET_DIR`, `build.target-dir`) a same-named package
//! that the other workspace built later counts as fresh, and the check
//! reports a library it never compiled.

use std::{
    path::{Path, PathBuf},
    process::Command,
};

use ix_trace_rs::implements;
use serde_json::Value;

use crate::error::{Code, Error, Result};

/// Workspace members with a library target, in metadata order.
pub fn library_packages(metadata: &Value) -> Result<Vec<String>> {
    let invalid = || {
        Error::new(
            Code::InvalidMetadata,
            "cargo metadata has no packages array",
        )
    };
    let packages = metadata
        .get("packages")
        .and_then(Value::as_array)
        .ok_or_else(invalid)?;
    let mut names = Vec::new();
    for package in packages {
        let name = package
            .get("name")
            .and_then(Value::as_str)
            .ok_or_else(invalid)?;
        let has_library = package
            .get("targets")
            .and_then(Value::as_array)
            .ok_or_else(invalid)?
            .iter()
            .filter_map(|target| target.get("kind").and_then(Value::as_array))
            .flatten()
            .any(|kind| matches!(kind.as_str(), Some("lib" | "rlib")));
        if has_library {
            names.push(name.to_owned());
        }
    }
    Ok(names)
}

/// The target directory the per-package checks build in:
/// `<target_directory>/default-feature-lib/<key>`, where the key is a
/// 64-bit FNV-1a hash of `workspace_root`. Distinct workspaces never share
/// build artifacts, and repeated runs on one workspace reuse theirs.
#[implements("FR-059-AC-22")]
pub fn isolated_target_dir(metadata: &Value) -> Result<PathBuf> {
    let field = |name: &str| {
        metadata.get(name).and_then(Value::as_str).ok_or_else(|| {
            Error::new(
                Code::InvalidMetadata,
                format!("cargo metadata has no {name}"),
            )
        })
    };
    let target = field("target_directory")?;
    let root = field("workspace_root")?;
    let key = root.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
    });
    Ok(Path::new(target)
        .join("default-feature-lib")
        .join(format!("{key:016x}")))
}

/// The first error lines of a failed check, for the report.
fn first_errors(stderr: &str) -> String {
    stderr
        .lines()
        .filter(|line| line.starts_with("error"))
        .take(3)
        .map(|line| format!("      {line}\n"))
        .collect()
}

/// Check each library package alone, with default features, in sequence.
#[implements("FR-059-AC-22")]
pub fn run(root: &Path) -> Result<(String, bool)> {
    let manifest = root.join("Cargo.toml");
    let output = Command::new("cargo")
        .args(["metadata", "--format-version=1", "--no-deps", "--offline"])
        .arg("--manifest-path")
        .arg(&manifest)
        .output()
        .map_err(|error| Error::io(&manifest, error))?;
    if !output.status.success() {
        return Err(Error::new(
            Code::CargoMetadata,
            format!(
                "cargo metadata failed for {}: {}",
                manifest.display(),
                String::from_utf8_lossy(&output.stderr)
            ),
        ));
    }
    let metadata: Value = serde_json::from_slice(&output.stdout)
        .map_err(|error| Error::new(Code::InvalidMetadata, error.to_string()))?;
    let packages = library_packages(&metadata)?;
    let target_dir = isolated_target_dir(&metadata)?;
    let locked = root.join("Cargo.lock").is_file();
    let mut report = format!(
        "FR-059-AC-22 default-feature library check: {} packages\n",
        packages.len()
    );
    let mut passed = true;
    for package in &packages {
        let mut command = Command::new("cargo");
        command
            .arg("check")
            .arg("--manifest-path")
            .arg(&manifest)
            .arg("--target-dir")
            .arg(&target_dir)
            // A configured `build.build-dir` would otherwise keep the
            // fingerprints in the shared directory.
            .env("CARGO_BUILD_BUILD_DIR", &target_dir);
        if locked {
            command.arg("--locked");
        }
        let check = command
            .args(["-p", package, "--lib"])
            .output()
            .map_err(|error| Error::io(&manifest, error))?;
        if check.status.success() {
            continue;
        }
        passed = false;
        report.push_str(&format!(
            "FAIL {package}: cargo check -p {package} --lib\n{}",
            first_errors(&String::from_utf8_lossy(&check.stderr))
        ));
    }
    report.push_str(if passed { "PASS\n" } else { "FAIL\n" });
    Ok((report, passed))
}
