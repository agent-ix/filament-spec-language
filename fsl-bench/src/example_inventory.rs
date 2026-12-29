// SPDX-License-Identifier: AGPL-3.0-or-later
//! Inventory the published customer-facing examples without executing them.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

use serde::{Deserialize, Serialize};

use crate::external_examples::{CASES, ROVER_TUTORIAL};
use crate::run_record::Metric;

/// All manifest cases at one immutable `filament-examples` revision.
#[derive(Debug, Serialize)]
pub struct ExampleInventory {
    /// Machine-readable envelope identity.
    pub schema: &'static str,
    /// Envelope version.
    pub version: u16,
    /// Git revision that supplied the manifest blobs.
    pub examples_revision: String,
    /// Number of system manifests included in this population.
    pub manifest_count: usize,
    /// Number of uniquely identified manifest cases in this population.
    pub case_count: usize,
    /// Cases in manifest-path and then authored order.
    pub cases: Vec<ExampleCase>,
}

/// Authored expectations and collection availability for one published case.
#[derive(Debug, Serialize)]
pub struct ExampleCase {
    /// Stable system/id case identity.
    pub case: String,
    /// Path of the declaring manifest in the pinned tree.
    pub manifest_path: String,
    /// Complete authored command including arguments.
    pub manifest_command: String,
    /// First word of the authored command.
    pub command_family: String,
    /// Expected process exit, as declared by the manifest.
    pub expected_exit: i32,
    /// Expected verdict, when declared by the manifest.
    pub expected_verdict: Metric<String>,
    /// Authored lifecycle status, not an execution result.
    pub manifest_status: String,
    /// Membership in the configured example campaign, not evidence of a run.
    pub campaign_selected: bool,
    /// Runtime route evidence has to come from a separate observation.
    pub route_attestation: Metric<String>,
    /// Wall time has to come from a separate observation.
    pub wall_ns: Metric<u128>,
}

#[derive(Deserialize)]
struct Manifest {
    name: String,
    case: Vec<ManifestCase>,
}

#[derive(Deserialize)]
struct ManifestCase {
    id: String,
    command: String,
    expect_exit: i32,
    expect_verdict: Option<String>,
    status: String,
}

/// Census every tracked `examples/<system>/example.toml` in the agreed tree.
/// Manifests are loaded from Git blobs so working-tree edits and untracked files
/// cannot change the population. Commands and manifest oracles are not run.
///
/// # Errors
/// Returns an error for a mismatched revision, missing tree, invalid manifest,
/// or duplicate case identity.
pub fn collect(root: &Path, expected_examples_revision: &str) -> Result<ExampleInventory, String> {
    if expected_examples_revision.len() != 40
        || !expected_examples_revision
            .bytes()
            .all(|byte| byte.is_ascii_hexdigit())
    {
        return Err("expected examples revision must be a full 40-digit SHA-1".to_owned());
    }
    let head = git(root, &["rev-parse", "--verify", "HEAD"])?;
    let revision = head.trim();
    if revision != expected_examples_revision {
        return Err(format!(
            "examples checkout {revision} differs from expected {expected_examples_revision}"
        ));
    }
    let paths = git(
        root,
        &[
            "ls-tree",
            "-r",
            "-z",
            "--name-only",
            revision,
            "--",
            "examples",
        ],
    )?;
    let mut manifests: Vec<_> = paths
        .split('\0')
        .filter_map(|path| {
            let (directory, rest) = path.strip_prefix("examples/")?.split_once('/')?;
            (rest == "example.toml").then_some((directory, path))
        })
        .collect();
    manifests.sort_unstable();
    if manifests.is_empty() {
        return Err(format!("no example manifests at {revision}"));
    }

    let mut cases = Vec::new();
    let mut seen = BTreeSet::new();
    for (system, path) in &manifests {
        let blob = git(root, &["cat-file", "blob", &format!("{revision}:{path}")])?;
        let manifest: Manifest =
            toml::from_str(&blob).map_err(|error| format!("read {path}: {error}"))?;
        if manifest.name != *system {
            return Err(format!(
                "{path} declares system {} rather than {system}",
                manifest.name
            ));
        }
        for authored in manifest.case {
            let case = format!("{system}/{}", authored.id);
            if !seen.insert(case.clone()) {
                return Err(format!("duplicate published example case {case}"));
            }
            let command_family = authored
                .command
                .split_whitespace()
                .next()
                .ok_or_else(|| format!("empty published command for {case}"))?
                .to_owned();
            let campaign_selected = CASES
                .into_iter()
                .chain([ROVER_TUTORIAL])
                .any(|candidate| candidate.system == *system && candidate.id == authored.id);
            let route_attestation = if matches!(command_family.as_str(), "analyze" | "run") {
                Metric::NotMeasured {
                    reason:
                        "manifest declares a command; route and execution need a runtime receipt"
                            .to_owned(),
                }
            } else {
                Metric::Unavailable {
                    reason: "command family is outside the Analyze/Run example campaign".to_owned(),
                }
            };
            cases.push(ExampleCase {
                case,
                manifest_path: (*path).to_owned(),
                manifest_command: authored.command,
                command_family,
                expected_exit: authored.expect_exit,
                expected_verdict: authored.expect_verdict.map_or_else(
                    || Metric::Unavailable {
                        reason: "manifest declares an exit and supplies no verdict oracle"
                            .to_owned(),
                    },
                    |value| Metric::Observed { value },
                ),
                manifest_status: authored.status,
                campaign_selected,
                route_attestation,
                wall_ns: Metric::NotMeasured {
                    reason: "inventory reads the manifest without executing the command".to_owned(),
                },
            });
        }
    }
    Ok(ExampleInventory {
        schema: "fsl-bench/example-inventory",
        version: 1,
        examples_revision: revision.to_owned(),
        manifest_count: manifests.len(),
        case_count: cases.len(),
        cases,
    })
}

fn git(root: &Path, args: &[&str]) -> Result<String, String> {
    let output = Command::new("git")
        .env("GIT_NO_REPLACE_OBJECTS", "1")
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|error| format!("start git {}: {error}", args.join(" ")))?;
    if output.status.success() {
        String::from_utf8(output.stdout)
            .map_err(|error| format!("decode git {}: {error}", args.join(" ")))
    } else {
        Err(format!(
            "git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&output.stderr).trim()
        ))
    }
}
