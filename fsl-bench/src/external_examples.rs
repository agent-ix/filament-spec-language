// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end example runs against a separately checked-out
//! `filament-examples` repository. The root is supplied by the caller; no
//! example source or request is copied into this crate.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

/// One manifest case selected for the performance campaign.
#[derive(Clone, Copy, Debug)]
pub struct Case {
    /// Criterion group for the operation being measured.
    pub axis: &'static str,
    /// Example system name, such as `rover`.
    pub system: &'static str,
    /// Case identifier from that system's `example.toml`.
    pub id: &'static str,
}

/// Current example-backed workload rows. These identifiers are resolved from
/// the checkout passed to [`run`], so its manifest remains authoritative.
pub const CASES: [Case; 4] = [
    Case {
        axis: "zone",
        system: "rover",
        id: "timed-zone-deadline-holds",
    },
    Case {
        axis: "exact_probability",
        system: "architecture",
        id: "staged-exact-reachability",
    },
    Case {
        axis: "analyze",
        system: "rover",
        id: "controller-refinement",
    },
    Case {
        axis: "counterexample_replay",
        system: "lock",
        id: "analyze-served-weak-each",
    },
];

/// A command from one example manifest.
#[derive(Debug)]
pub struct ResolvedCase {
    /// Working directory for the FSL invocation.
    pub directory: PathBuf,
    /// FSL command and arguments, including the runner's JSON output option.
    pub arguments: Vec<String>,
    /// Expected process exit code in the manifest.
    pub expected_exit: i32,
}

fn manifest_component(value: &str) -> bool {
    !value.is_empty()
        && value
            .chars()
            .all(|character| character.is_ascii_alphanumeric() || matches!(character, '-' | '_'))
}

/// Resolve a case from the separately checked-out examples tree.
pub fn resolve(root: &Path, system: &str, id: &str) -> Result<ResolvedCase, String> {
    if !manifest_component(system) || !manifest_component(id) {
        return Err(format!("invalid examples case identifier {system}/{id}"));
    }
    let root = root
        .canonicalize()
        .map_err(|error| format!("resolve examples root {}: {error}", root.display()))?;
    let directory = root
        .join("examples")
        .join(system)
        .canonicalize()
        .map_err(|error| format!("resolve examples system {system}: {error}"))?;
    if !directory.starts_with(&root) {
        return Err(format!("examples system escapes root: {system}"));
    }
    let manifest_path = directory
        .join("example.toml")
        .canonicalize()
        .map_err(|error| format!("resolve examples manifest for {system}: {error}"))?;
    if !manifest_path.starts_with(&root) {
        return Err(format!("examples manifest escapes root: {system}"));
    }
    let manifest = std::fs::read_to_string(&manifest_path)
        .map_err(|error| format!("read {}: {error}", manifest_path.display()))?;
    let manifest: toml::Value = toml::from_str(&manifest)
        .map_err(|error| format!("parse {}: {error}", manifest_path.display()))?;
    let cases = manifest
        .get("case")
        .and_then(toml::Value::as_array)
        .ok_or_else(|| format!("{} has no [[case]] entries", manifest_path.display()))?;
    let case = cases
        .iter()
        .find(|case| case.get("id").and_then(toml::Value::as_str) == Some(id))
        .ok_or_else(|| format!("case {system}/{id} is absent from the examples manifest"))?;
    let command = case
        .get("command")
        .and_then(toml::Value::as_str)
        .ok_or_else(|| format!("case {system}/{id} has no command"))?;
    let expected_exit = case
        .get("expect_exit")
        .and_then(toml::Value::as_integer)
        .ok_or_else(|| format!("case {system}/{id} has no integer expect_exit"))?;
    let expected_exit = i32::try_from(expected_exit)
        .map_err(|_| format!("case {system}/{id} expect_exit does not fit i32"))?;
    let mut arguments = command
        .split_whitespace()
        .map(str::to_owned)
        .collect::<Vec<_>>();
    arguments.extend(["--format".to_owned(), "json".to_owned()]);
    Ok(ResolvedCase {
        directory,
        arguments,
        expected_exit,
    })
}

/// Run one manifest case and return its wall time. A wrong exit code or an
/// inability to start the driver is reported as an error, never timed as a
/// successful workload.
pub fn run(root: &Path, driver: &Path, system: &str, id: &str) -> Result<Duration, String> {
    let case = resolve(root, system, id)?;
    run_resolved(&case, driver, system, id)
}

/// Run a previously resolved case and return its wall time. Manifest parsing
/// stays outside benchmark iterations.
pub fn run_resolved(
    case: &ResolvedCase,
    driver: &Path,
    system: &str,
    id: &str,
) -> Result<Duration, String> {
    let start = Instant::now();
    let output = Command::new(driver)
        .args(&case.arguments)
        .current_dir(&case.directory)
        .output()
        .map_err(|error| format!("start {}: {error}", driver.display()))?;
    let elapsed = start.elapsed();
    let actual = output.status.code().unwrap_or(-1);
    if actual != case.expected_exit {
        return Err(format!(
            "{system}/{id}: expected exit {}, got {actual}; stdout={:?}; stderr={:?}",
            case.expected_exit,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        ));
    }
    Ok(elapsed)
}

/// Peak RSS among child processes waited for by this process, in KiB.
/// Call from a fresh probe process after one example run because the OS value
/// is monotone for the process lifetime.
pub fn children_peak_rss_kib() -> Option<u64> {
    let kib = u64::try_from(
        nix::sys::resource::getrusage(nix::sys::resource::UsageWho::RUSAGE_CHILDREN)
            .ok()?
            .max_rss(),
    )
    .ok()?;
    #[cfg(target_os = "macos")]
    {
        Some(kib / 1024)
    }
    #[cfg(not(target_os = "macos"))]
    {
        Some(kib)
    }
}
