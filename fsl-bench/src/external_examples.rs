// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end example runs against a separately checked-out
//! `filament-examples` repository. The root is supplied by the caller; no
//! example source or request is copied into this crate.

use filament_exact::Cancel;
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::DispositionDiagnostic;
use fsl_route::CandidateOutcome;
use std::path::{Path, PathBuf};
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
    /// The request-file command selected by the example manifest.
    pub command: CommandKind,
    /// Absolute request path; its parent is the request's dependency base.
    pub request: PathBuf,
    /// Expected FSL command exit code in the manifest.
    pub expected_exit: i32,
    /// Checked I2 visit limit supplied by an analyze command.
    pub i2_steps: Option<u64>,
}

/// Supported FSL request-file command families in the campaign.
#[derive(Clone, Copy, Debug)]
pub enum CommandKind {
    /// Native analyze request, including its analysis and witness settlement.
    Analyze,
    /// Native run request for the rover tutorial case.
    Run,
}

/// Negotiation for the built-in FSL engines: accept a unique candidate.
pub(crate) struct Supported;

impl Negotiate for Supported {
    fn negotiate(
        &mut self,
        _item: &fsl_analyze::analyze::ClaimItem,
        candidates: &CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        Ok(match candidates {
            CandidateOutcome::Candidates(set) => match set.candidates() {
                [candidate] => (
                    fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                    None,
                ),
                _ => (fsl_route::routing::RouteDisposition::Unsupported, None),
            },
            CandidateOutcome::UnknownBackend(_) => {
                (fsl_route::routing::RouteDisposition::Unsupported, None)
            }
        })
    }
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
    let parts = command.split_whitespace().collect::<Vec<_>>();
    let (command, request, i2_steps) = match parts.as_slice() {
        ["analyze", request] => (CommandKind::Analyze, *request, None),
        ["analyze", request, "--limit", setting] => (
            CommandKind::Analyze,
            *request,
            Some(analyze_steps(setting)?),
        ),
        ["run", request] => (CommandKind::Run, *request, None),
        _ => {
            return Err(format!(
                "case {system}/{id} has an unsupported command: {command}"
            ))
        }
    };
    let request = Path::new(request);
    if request.is_absolute() {
        return Err(format!("case {system}/{id} request path must be relative"));
    }
    let request = directory
        .join(request)
        .canonicalize()
        .map_err(|error| format!("resolve request for {system}/{id}: {error}"))?;
    if !request.starts_with(&directory) {
        return Err(format!(
            "case {system}/{id} request escapes its system directory"
        ));
    }
    Ok(ResolvedCase {
        command,
        request,
        expected_exit,
        i2_steps,
    })
}

// The lock example predates the change in spelling of the I2 visit limit.
fn analyze_steps(setting: &str) -> Result<u64, String> {
    setting
        .strip_prefix("i2.steps=")
        .or_else(|| setting.strip_prefix("i2.work_units="))
        .and_then(|number| number.parse().ok())
        .ok_or_else(|| format!("unsupported analyze limit: {setting}"))
}

/// Resolve and run one manifest case, returning its wall time.
pub fn run(root: &Path, system: &str, id: &str) -> Result<Duration, String> {
    let case = resolve(root, system, id)?;
    run_resolved(&case, system, id)
}

/// Run a previously resolved case and return its wall time. Manifest parsing
/// stays outside benchmark iterations.
pub fn run_resolved(case: &ResolvedCase, system: &str, id: &str) -> Result<Duration, String> {
    let start = Instant::now();
    let outcome = match case.command {
        CommandKind::Analyze => {
            use fsl_command::command::{analyze_with_limits, CommandLimits, RunLimits};
            let mut limits = CommandLimits::analyze();
            if let Some(steps) = case.i2_steps {
                limits
                    .set(fsl_foundation::Setting::I2Steps, steps)
                    .map_err(|error| format!("analyze I2 limit: {error:?}"))?;
            }
            analyze_with_limits(
                &case.request,
                RunLimits::default(),
                &limits,
                &mut Supported,
                &Cancel::new(),
            )
        }
        CommandKind::Run => fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
            &case.request,
            &mut Supported,
        )),
    }
    .map_err(|error| format!("{system}/{id} request failed: {error}"))?;
    let elapsed = start.elapsed();
    let actual = i32::from(outcome.exit_code);
    if actual != case.expected_exit {
        return Err(format!(
            "{system}/{id}: expected exit {}, got {actual}",
            case.expected_exit
        ));
    }
    Ok(elapsed)
}

#[cfg(test)]
mod tests {
    #[test]
    fn analyze_steps_preserves_the_manifest_bound_and_rejects_unknown_options() {
        assert_eq!(
            super::analyze_steps("i2.work_units=50000000"),
            Ok(50_000_000)
        );
        assert_eq!(super::analyze_steps("i2.steps=0"), Ok(0));
        assert!(super::analyze_steps("i2.steps=-1").is_err());
        assert!(super::analyze_steps("other=100").is_err());
    }
}
