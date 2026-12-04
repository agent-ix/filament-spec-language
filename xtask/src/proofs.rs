// SPDX-License-Identifier: AGPL-3.0-or-later
//! `cargo xtask proofs`: runs every Kani harness of the workspace crates that
//! hold them and fails when one fails, when `cargo kani` is absent, or when a
//! crate that holds harnesses runs none.
//!
//! The crates are discovered, not listed: a workspace crate whose sources
//! contain a `#[kani::proof]` attribute is run with `cargo kani --package`,
//! and `cargo kani` finds the harnesses of each crate itself. A new harness,
//! or a new crate with one, needs no edit here.

use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use crate::error::{Error, Result};
use crate::Outcome;

const USAGE: &str = "usage: cargo xtask proofs";

/// The attribute that makes a function a Kani harness.
const HARNESS_ATTRIBUTE: &str = "#[kani::proof";

/// The lines of a failed run's output kept in its error.
const FAILURE_TAIL_LINES: usize = 40;

/// Run the Kani harnesses of every proof crate with the `cargo` on `PATH`.
pub fn run(workspace_root: &Path, operands: &[OsString]) -> Result<Outcome> {
    if !operands.is_empty() {
        return Err(Error::Usage(USAGE));
    }
    run_with(OsStr::new("cargo"), workspace_root)
}

/// Run the Kani harnesses of every proof crate through `cargo`.
pub(crate) fn run_with(cargo: &OsStr, workspace_root: &Path) -> Result<Outcome> {
    ensure_kani(cargo, workspace_root)?;
    let packages = proof_packages(cargo, workspace_root)?;
    let mut summary = String::new();
    for package in &packages {
        let output = cargo_output(
            cargo,
            workspace_root,
            &["kani", "--package", package, "--output-format=terse"],
        )?;
        let text = combined_text(&output);
        if !output.status.success() {
            return Err(Error::ProofsFailed {
                package: package.clone(),
                reason: format!("{}", output.status),
                tail: tail(&text),
            });
        }
        let Some(found) = harness_summary(&text).filter(|found| found.total > 0) else {
            return Err(Error::ProofsNoHarnesses {
                package: package.clone(),
            });
        };
        if found.failures > 0 {
            return Err(Error::ProofsFailed {
                package: package.clone(),
                reason: format!("{} failures", found.failures),
                tail: tail(&text),
            });
        }
        let _ = writeln!(
            summary,
            "proofs ok: {package}: {} harnesses verified",
            found.total
        );
    }
    Ok(Outcome::success(summary))
}

fn ensure_kani(cargo: &OsStr, workspace_root: &Path) -> Result<()> {
    let present = cargo_output(cargo, workspace_root, &["kani", "--version"])?
        .status
        .success();
    if present {
        Ok(())
    } else {
        Err(Error::ProofsKaniMissing)
    }
}

fn cargo_output(cargo: &OsStr, workspace_root: &Path, arguments: &[&str]) -> Result<Output> {
    Command::new(cargo)
        .args(arguments)
        .current_dir(workspace_root)
        .output()
        .map_err(|source| Error::io(Path::new(cargo), source))
}

fn combined_text(output: &Output) -> String {
    let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    text
}

fn tail(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    lines[lines.len().saturating_sub(FAILURE_TAIL_LINES)..].join("\n")
}

/// The counts of Kani's closing line, `Complete - N successfully verified
/// harnesses, F failures, T total.`, when the run printed one.
fn harness_summary(text: &str) -> Option<HarnessSummary> {
    let line = text
        .lines()
        .rev()
        .find(|line| line.trim_start().starts_with("Complete - "))?;
    let mut numbers = line
        .split(|c: char| !c.is_ascii_digit())
        .filter(|number| !number.is_empty())
        .map(str::parse::<u64>);
    let _verified = numbers.next()?.ok()?;
    let failures = numbers.next()?.ok()?;
    let total = numbers.next()?.ok()?;
    Some(HarnessSummary { failures, total })
}

#[derive(Clone, Copy)]
struct HarnessSummary {
    failures: u64,
    total: u64,
}

/// The workspace crates whose target sources hold a Kani harness, by package
/// name.
pub(crate) fn proof_packages(cargo: &OsStr, workspace_root: &Path) -> Result<Vec<String>> {
    let output = cargo_output(
        cargo,
        workspace_root,
        &["metadata", "--no-deps", "--format-version", "1"],
    )?;
    if !output.status.success() {
        return Err(Error::ProofsMetadata(format!(
            "cargo metadata failed:\n{}",
            tail(&combined_text(&output))
        )));
    }
    let metadata: serde_json::Value = serde_json::from_slice(&output.stdout)
        .map_err(|error| Error::ProofsMetadata(format!("cargo metadata is not JSON: {error}")))?;
    let packages = metadata["packages"]
        .as_array()
        .ok_or_else(|| Error::ProofsMetadata("cargo metadata lists no packages".to_owned()))?;
    let mut found = Vec::new();
    for package in packages {
        let (Some(name), Some(manifest)) =
            (package["name"].as_str(), package["manifest_path"].as_str())
        else {
            return Err(Error::ProofsMetadata(
                "a cargo metadata package has no name or manifest path".to_owned(),
            ));
        };
        let manifest_directory = Path::new(manifest).parent();
        let mut holds = false;
        for target in package["targets"].as_array().into_iter().flatten() {
            let kinds = target["kind"].as_array().into_iter().flatten();
            let compiled = kinds
                .filter_map(serde_json::Value::as_str)
                .any(|kind| kind != "custom-build");
            let Some(source) = target["src_path"].as_str().map(Path::new) else {
                continue;
            };
            if !compiled {
                continue;
            }
            // A package at the workspace root shares its directory with the
            // other members, so only a target's own source folder is read.
            holds = holds
                || match source.parent() {
                    Some(root) if Some(root) != manifest_directory => holds_harness(root)?,
                    _ => file_holds_harness(source)?,
                };
        }
        if holds {
            found.push(name.to_owned());
        }
    }
    found.sort();
    if found.is_empty() {
        return Err(Error::ProofsMetadata(format!(
            "no workspace crate holds a `{HARNESS_ATTRIBUTE}` harness"
        )));
    }
    Ok(found)
}

/// Whether a Rust source under `directory` has a line that starts a harness
/// attribute. Build output and hidden directories are not sources.
fn holds_harness(directory: &Path) -> Result<bool> {
    let entries = fs::read_dir(directory).map_err(|error| Error::io(directory, error))?;
    for entry in entries {
        let entry = entry.map_err(|error| Error::io(directory, error))?;
        let path = entry.path();
        let file_type = entry.file_type().map_err(|error| Error::io(&path, error))?;
        let skipped = path
            .file_name()
            .and_then(OsStr::to_str)
            .is_none_or(|name| name == "target" || name.starts_with('.'));
        if skipped || file_type.is_symlink() {
            continue;
        }
        let holds = if file_type.is_dir() {
            holds_harness(&path)?
        } else if path.extension() == Some(OsStr::new("rs")) {
            file_holds_harness(&path)?
        } else {
            false
        };
        if holds {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether the Rust source `path` has a line that starts a harness attribute.
fn file_holds_harness(path: &Path) -> Result<bool> {
    Ok(fs::read_to_string(path)
        .map_err(|error| Error::io(path, error))?
        .lines()
        .any(|line| line.trim_start().starts_with(HARNESS_ATTRIBUTE)))
}
