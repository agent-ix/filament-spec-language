// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end example runs against a separately checked-out
//! `filament-examples` repository. The root is supplied by the caller; no
//! example source or request is copied into this crate.

use filament_exact::Cancel;
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::DispositionDiagnostic;
use fsl_route::CandidateOutcome;
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

#[path = "example_campaign.rs"]
pub mod campaign;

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

/// Rover tutorial request included in the examples performance campaign.
pub const ROVER_TUTORIAL: Case = Case {
    axis: "examples",
    system: "rover",
    id: "safe-stop-in-time",
};

/// A command from one example manifest.
#[derive(Debug)]
pub struct ResolvedCase {
    /// The request-file command selected by the example manifest.
    pub command: CommandKind,
    /// Absolute request path; its parent is the request's dependency base.
    pub request: PathBuf,
    /// Absolute input-record path for a manifest-selected monitor, if any.
    pub input: Option<PathBuf>,
    /// Expected FSL command exit code in the manifest.
    pub expected_exit: i32,
}

/// Supported FSL request-file command families in the campaign.
#[derive(Clone, Copy, Debug)]
pub enum CommandKind {
    /// Native source-only compile request.
    Compile,
    /// Native analyze request, including its analysis and witness settlement.
    Analyze,
    /// Native run request for the rover tutorial case.
    Run,
    /// Native monitor request with a manifest-selected record stream.
    Monitor,
}

impl CommandKind {
    fn as_str(self) -> &'static str {
        match self {
            Self::Compile => "compile",
            Self::Analyze => "analyze",
            Self::Run => "run",
            Self::Monitor => "monitor",
        }
    }
}

/// One direct observation of the native request and its typed outcome.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Observation {
    /// Example manifest identity, in `system/case` form.
    pub case: String,
    /// Command family selected by the example manifest.
    pub command: String,
    /// Exact work enclosed by `request_wall_ns`.
    pub measurement_scope: String,
    /// Nanoseconds from entering the native request API through encoding its
    /// outcome document. Process startup, manifest resolution and this report
    /// envelope's serialization and output are outside this interval.
    pub request_wall_ns: u128,
    /// Exit code returned by the command or its typed request refusal.
    pub returned_exit: i32,
    /// Exit code declared by the example manifest.
    pub expected_manifest_exit: i32,
    /// Byte length of the encoded native outcome document, excluding this
    /// observation envelope and any CLI framing bytes.
    pub native_outcome_json_bytes: usize,
    /// Exact UTF-8 JSON text encoded for the native result or typed refusal.
    /// The enclosing observation JSON stores this as a string so its length
    /// and original serialized bytes remain independently inspectable.
    pub native_outcome_json: String,
    /// Typed command failure, when request execution returned one.
    pub request_error: Option<RequestError>,
    /// Typed category of the returned outcome, when the command supplies one.
    pub typed_outcome_category: Option<String>,
    /// Whether the observed exit matches the example manifest's expectation.
    pub matches_manifest: bool,
}

/// Typed command failure retained by an example observation.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RequestError {
    /// Stable category returned by the command's typed failure.
    pub category: String,
    /// Debug form of the typed cause, preserving its variant and fields.
    pub typed_cause: String,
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
    let command = current_command(system, id, command);
    let parts = command.split_whitespace().collect::<Vec<_>>();
    let (command, request, input) = match parts.as_slice() {
        ["compile", request] => (CommandKind::Compile, *request, None),
        ["analyze", request] => (CommandKind::Analyze, *request, None),
        ["run", request] => (CommandKind::Run, *request, None),
        ["monitor", request, "--input", input] => {
            (CommandKind::Monitor, *request, Some(*input))
        }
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
    let input = input
        .map(|input| {
            let input = Path::new(input);
            if input.is_absolute() {
                return Err(format!(
                    "case {system}/{id} input path must be relative"
                ));
            }
            let input = directory
                .join(input)
                .canonicalize()
                .map_err(|error| format!("resolve input for {system}/{id}: {error}"))?;
            if !input.starts_with(&directory) {
                return Err(format!(
                    "case {system}/{id} input escapes its system directory"
                ));
            }
            Ok(input)
        })
        .transpose()?;
    Ok(ResolvedCase {
        command,
        request,
        input,
        expected_exit,
    })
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
    let actual = match case.command {
        CommandKind::Compile => match fsl_command::command::compile(
            &fsl_command::command::CompileRequest::new(&case.request),
        ) {
            Ok(_) => 0,
            Err(error) => i32::from(error.category().exit_code()),
        },
        CommandKind::Analyze => i32::from(
            fsl_command::command::analyze(&case.request, &mut Supported, &Cancel::new())
                .map_err(|error| format!("{system}/{id} request failed: {error}"))?
                .exit_code,
        ),
        CommandKind::Run => i32::from(
            fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
                &case.request,
                &mut Supported,
            ))
            .map_err(|error| format!("{system}/{id} request failed: {error}"))?
            .exit_code,
        ),
        CommandKind::Monitor => {
            use std::io::BufRead;

            let input = case
                .input
                .as_ref()
                .ok_or_else(|| format!("{system}/{id} monitor case has no input records"))?;
            let file = std::fs::File::open(input)
                .map_err(|error| format!("{system}/{id} open {}: {error}", input.display()))?;
            let records = std::io::BufReader::new(file).split(b'\n');
            let caller = fsl_command::command::CommandLimits::monitor(
                fsl_command::command::MonitorPreparationLimits {
                    work: u64::MAX,
                    storage: 268_435_456,
                },
            );
            let options = fsl_analyze::provider::ProviderOptions::default();
            let mut negotiate = Supported;
            let mut sink = |_: &fsl_command::command::MonitorEvent| {};
            match fsl_command::command::monitor(
                &case.request,
                records,
                &mut sink,
                fsl_command::command::MonitorProviders {
                    negotiate: &mut negotiate,
                    providers: Vec::new(),
                    options: &options,
                },
                fsl_command::command::RunLimits::default(),
                &caller,
                &Cancel::new(),
            ) {
                Ok(summary) => i32::from(summary.exit_code),
                Err(error) => i32::from(error.category().exit_code()),
            }
        }
    };
    let elapsed = start.elapsed();
    if actual != case.expected_exit {
        return Err(format!(
            "{system}/{id}: expected exit {}, got {actual}",
            case.expected_exit
        ));
    }
    Ok(elapsed)
}

/// Observe one real native request after resolving its manifest outside the
/// measurement interval. A manifest mismatch is returned as data for the
/// caller to retain alongside the measurement.
pub fn observe(root: &Path, system: &str, id: &str) -> Result<Observation, String> {
    let case = resolve(root, system, id)?;
    observe_resolved(&case, system, id)
}

fn observe_resolved(case: &ResolvedCase, system: &str, id: &str) -> Result<Observation, String> {
    let start = Instant::now();
    let result = invoke(case).ok_or_else(|| {
        format!("{system}/{id}: observation currently supports analyze and run requests")
    })?;
    let (returned_exit, encoded, request_wall_ns) = match &result {
        Ok(outcome) => {
            let returned_exit = i32::from(outcome.exit_code);
            let encoded = outcome.value.to_bytes();
            let request_wall_ns = start.elapsed().as_nanos();
            (returned_exit, encoded, request_wall_ns)
        }
        Err(error) => {
            let returned_exit = i32::from(error.category().exit_code());
            let document = error.outcome_document();
            let encoded = fsl_command::outcome_format::outcome_document_bytes(&document);
            let request_wall_ns = start.elapsed().as_nanos();
            (returned_exit, encoded, request_wall_ns)
        }
    };
    let encoded =
        encoded.map_err(|error| format!("encode {system}/{id} native outcome: {error}"))?;
    let request_error = result.as_ref().err().map(|error| RequestError {
        category: error.category().as_str().to_owned(),
        typed_cause: format!("{:?}", error.cause),
    });
    let typed_outcome_category = match &result {
        Ok(outcome) => native_result_category(outcome.value.as_value()).or_else(|| {
            outcome
                .outcome
                .as_ref()
                .map(|document| document.category().as_str().to_owned())
        }),
        Err(error) => Some(error.category().as_str().to_owned()),
    };
    drop(result);
    let native_outcome_json = String::from_utf8(encoded)
        .map_err(|error| format!("encode {system}/{id} outcome as UTF-8 JSON: {error}"))?;
    Ok(Observation {
        case: format!("{system}/{id}"),
        command: case.command.as_str().to_owned(),
        measurement_scope: "native_request_intake_through_native_outcome_serialization".to_owned(),
        request_wall_ns,
        returned_exit,
        expected_manifest_exit: case.expected_exit,
        native_outcome_json_bytes: native_outcome_json.len(),
        native_outcome_json,
        request_error,
        typed_outcome_category,
        matches_manifest: returned_exit == case.expected_exit,
    })
}

fn native_result_category(value: &serde_json::Value) -> Option<String> {
    value
        .get("category")
        .and_then(serde_json::Value::as_str)
        .or_else(|| {
            value
                .get("disposition")
                .and_then(|disposition| disposition.get("category"))
                .and_then(serde_json::Value::as_str)
        })
        .map(str::to_owned)
}

fn invoke(
    case: &ResolvedCase,
) -> Option<Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>>> {
    Some(match case.command {
        CommandKind::Analyze => {
            fsl_command::command::analyze(&case.request, &mut Supported, &Cancel::new())
        }
        CommandKind::Run => fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
            &case.request,
            &mut Supported,
        )),
        CommandKind::Compile | CommandKind::Monitor => return None,
    })
}

// CommandLimits no longer admits the removed I2 work counter. Run just
// this historical fixture under today's defaults and retain its exit oracle.
fn current_command<'a>(system: &str, id: &str, command: &'a str) -> &'a str {
    match (system, id, command) {
        (
            "lock",
            "analyze-served-weak-each",
            "analyze requests/analyze/served-weak-each.json --limit i2.work_units=50000000",
        ) => "analyze requests/analyze/served-weak-each.json",
        _ => command,
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn analyze_steps_preserves_unrecognized_commands_for_rejection() {
        let id = "analyze-served-weak-each";
        let plain = "analyze requests/analyze/served-weak-each.json";
        let old = format!("{plain} --limit i2.work_units=50000000");
        assert_eq!(super::current_command("lock", id, &old), plain);
        assert_eq!(super::current_command("other", id, &old), old);
        assert_eq!(super::current_command("lock", "other", &old), old);
        for setting in ["i2.steps=0", "i2.work_units=1", "other=100"] {
            let changed = format!("{plain} --limit {setting}");
            assert_eq!(super::current_command("lock", id, &changed), changed);
        }
    }
}
