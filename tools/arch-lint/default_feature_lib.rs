// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-059-AC-22: every workspace library compiles alone with default features.
//!
//! A workspace build unifies features across members, so a library whose
//! production code needs a feature that only another member enables still
//! compiles there and fails for any consumer outside the workspace. Checking
//! one package at a time (`cargo check -p <package> --lib`) resolves features
//! for that package's own dependency closure only.
//!
//! Checks use the caller's `CARGO_TARGET_DIR` unchanged. A separate
//! workspace-keyed build directory keeps fingerprints from a same-named
//! package in another workspace from being treated as this workspace's
//! independent compile.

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

/// The Cargo build directory for workspace-keyed fingerprints:
/// `<target_directory>/default-feature-lib/<key>`, where the key is a
/// 64-bit FNV-1a hash of `workspace_root`. Cargo writes build outputs to the
/// caller's unchanged `CARGO_TARGET_DIR`; this directory only separates
/// fingerprint state between workspaces sharing that target.
#[implements("FR-059-AC-22")]
pub fn isolated_build_dir(metadata: &Value) -> Result<PathBuf> {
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

/// Build one Cargo command for an isolated package feature closure. Cargo
/// inherits the caller's target directory unchanged.
#[implements("FR-059-AC-22")]
fn check_command(
    manifest: &Path,
    package: &str,
    jobs: usize,
    locked: bool,
    build_dir: &Path,
) -> Command {
    let mut command = Command::new("cargo");
    command
        .arg("check")
        .arg("--manifest-path")
        .arg(manifest)
        .env("CARGO_BUILD_BUILD_DIR", build_dir);
    if locked {
        command.arg("--locked");
    }
    command
        .args(["-p", package, "--lib", "-j"])
        .arg(jobs.to_string());
    command
}

/// Build Cargo metadata's command. `cargo metadata` does not accept `-j`, so
/// forward the same caller limit through Cargo's standard environment.
#[implements("FR-059-AC-22")]
fn metadata_command(manifest: &Path, jobs: usize) -> Command {
    let mut command = Command::new("cargo");
    command
        .args(["metadata", "--format-version=1", "--no-deps", "--offline"])
        .env("CARGO_BUILD_JOBS", jobs.to_string())
        .arg("--manifest-path")
        .arg(manifest);
    command
}

/// Check every library package on its own with default features and caller
/// job limit.
#[implements("FR-059-AC-22")]
pub fn run(root: &Path, jobs: usize) -> Result<(String, bool)> {
    let manifest = root.join("Cargo.toml");
    let output = metadata_command(&manifest, jobs)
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
    let build_dir = isolated_build_dir(&metadata)?;
    let locked = root.join("Cargo.lock").is_file();
    let mut report = format!(
        "FR-059-AC-22 default-feature library check: {} packages\n",
        packages.len()
    );
    let mut passed = true;
    for package in &packages {
        let check = check_command(&manifest, package, jobs, locked, &build_dir)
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

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-059-AC-22")]
    #[test]
    fn compile_command_forwards_jobs_and_inherits_target_directory() {
        let manifest = Path::new("/workspace/Cargo.toml");
        let build_dir = Path::new("/caller-target/default-feature-lib/workspace-key");
        let command = check_command(manifest, "consumer", 7, true, build_dir);
        let args = command
            .get_args()
            .map(|arg| arg.to_string_lossy().into_owned())
            .collect::<Vec<_>>();
        assert_eq!(
            args,
            [
                "check",
                "--manifest-path",
                "/workspace/Cargo.toml",
                "--locked",
                "-p",
                "consumer",
                "--lib",
                "-j",
                "7"
            ]
        );
        assert!(!args.iter().any(|arg| arg == "--target-dir"));
        assert!(command.get_envs().all(|(key, _)| key != "CARGO_TARGET_DIR"));
        assert!(command
            .get_envs()
            .any(|(key, value)| key == "CARGO_BUILD_BUILD_DIR"
                && value == Some(build_dir.as_os_str())));

        let metadata = metadata_command(manifest, 7);
        let metadata_args = metadata
            .get_args()
            .map(|arg| arg.to_string_lossy().into_owned())
            .collect::<Vec<_>>();
        assert_eq!(
            metadata_args,
            [
                "metadata",
                "--format-version=1",
                "--no-deps",
                "--offline",
                "--manifest-path",
                "/workspace/Cargo.toml"
            ]
        );
        assert!(metadata
            .get_envs()
            .any(|(key, value)| key == "CARGO_BUILD_JOBS" && value == Some("7".as_ref())));
    }
}
