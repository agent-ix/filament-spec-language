// SPDX-License-Identifier: AGPL-3.0-or-later
//! `cargo xtask proofs`: runs every Kani harness of the crates that hold
//! them and fails when one fails, when `cargo kani` is absent, or when a
//! crate that should have harnesses runs none.
//!
//! The crate list names crates, never harnesses: `cargo kani` finds the
//! harnesses of each crate itself, so a new harness needs no edit here.

use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::path::Path;
use std::process::{Command, Output};

use crate::error::{Error, Result};
use crate::Outcome;

const USAGE: &str = "usage: cargo xtask proofs";

/// The crates that hold Kani harnesses.
const PROOF_CRATES: &[&str] = &["fsl-replay", "fsl-walk-grow"];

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
    let mut summary = String::new();
    for package in PROOF_CRATES {
        let output = cargo_output(
            cargo,
            workspace_root,
            &["kani", "--package", package, "--output-format=terse"],
        )?;
        let text = combined_text(&output);
        if !output.status.success() {
            return Err(Error::ProofsFailed {
                package,
                reason: format!("{}", output.status),
                tail: tail(&text),
            });
        }
        let Some(found) = harness_summary(&text).filter(|found| found.total > 0) else {
            return Err(Error::ProofsNoHarnesses { package });
        };
        if found.failures > 0 {
            return Err(Error::ProofsFailed {
                package,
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
