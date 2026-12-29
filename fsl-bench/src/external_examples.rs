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
    /// SHA-256 of the exact canonical native outcome bytes.
    pub native_outcome_sha256: String,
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
    observe_resolved(&case, system, id, None)
}

/// Exact native request output and the existing EN-1/refinement handoff probe.
#[cfg(feature = "handoff-allocation")]
#[derive(Debug, Serialize)]
pub struct HandoffProbeObservation {
    /// Canonical native result bytes and exit classification.
    pub observation: Observation,
    /// Engine-owned handoff counters for a native model or refinement check.
    /// Streaming monitor requests have no checker certificate handoff.
    pub probe: Option<HandoffProbeCounters>,
    /// Canonical ordered monitor events, when the row is a live stream.
    pub monitor_events: Option<Vec<String>>,
}

/// Retained capacity and graph-overlap fields from the engine-owned probe.
#[cfg(feature = "handoff-allocation")]
#[derive(Debug, Serialize)]
pub struct HandoffProbeCounters {
    /// Distinct canonical model keys observed during the run.
    pub distinct_model_keys: u64,
    /// Candidate edges emitted by model expansions.
    pub generated_successors: u64,
    /// Engine-retained state and metadata bytes.
    pub stored_state_bytes: u64,
    /// Engine-retained identity buffer bytes.
    pub stored_identity_bytes: u64,
    /// Distinct model keys shared across liveness binding graphs.
    pub liveness_model_graph_keys_shared_between_bindings: u64,
    /// Distinct automaton keys shared across liveness bindings.
    pub liveness_automaton_keys_shared_between_bindings: u64,
    /// Peak net live bytes during liveness component construction.
    pub liveness_component_build_peak_net_live_bytes: u64,
    /// Peak net live bytes during liveness certificate assembly.
    pub liveness_certificate_assembly_peak_net_live_bytes: u64,
    /// Retained capacity slots in liveness component handoffs.
    pub liveness_component_handoff_retained_vec_capacity_slots: u64,
    /// Peak net live bytes during safety certificate handoff.
    pub safety_certificate_handoff_peak_net_live_bytes: u64,
    /// Retained capacity slots during safety certificate handoff.
    pub safety_certificate_handoff_retained_vec_capacity_slots: u64,
    /// Peak net live bytes during refinement certificate transfer.
    pub refinement_certificate_transfer_peak_net_live_bytes: u64,
    /// Retained output capacity slots during refinement transfer.
    pub refinement_certificate_transfer_output_vec_capacity_slots: u64,
}

/// Observe a pinned external analyze request through the normal command path
/// with the feature-gated handoff counters attached to its existing checks.
#[cfg(feature = "handoff-allocation")]
pub fn observe_with_handoff_probe(
    root: &Path,
    system: &str,
    id: &str,
) -> Result<HandoffProbeObservation, String> {
    let case = resolve(root, system, id)?;
    if matches!(case.command, CommandKind::Monitor) {
        let (observation, monitor_events) = observe_monitor(&case, system, id)?;
        return Ok(HandoffProbeObservation {
            observation,
            probe: None,
            monitor_events: Some(monitor_events),
        });
    }
    let probe = std::sync::Arc::new(fsl_analyze::model_check::ModelCheckProbe::default());
    let observation = observe_resolved(&case, system, id, Some(std::sync::Arc::clone(&probe)))?;
    let snapshot = probe.snapshot();
    Ok(HandoffProbeObservation {
        observation,
        probe: Some(HandoffProbeCounters {
            distinct_model_keys: snapshot.distinct_model_keys,
            generated_successors: snapshot.generated_successors,
            stored_state_bytes: snapshot.stored_state_bytes,
            stored_identity_bytes: snapshot.stored_identity_bytes,
            liveness_model_graph_keys_shared_between_bindings: snapshot
                .liveness_model_graph_keys_shared_between_bindings,
            liveness_automaton_keys_shared_between_bindings: snapshot
                .liveness_automaton_keys_shared_between_bindings,
            liveness_component_build_peak_net_live_bytes: snapshot
                .liveness_component_build_peak_net_live_bytes,
            liveness_certificate_assembly_peak_net_live_bytes: snapshot
                .liveness_certificate_assembly_peak_net_live_bytes,
            liveness_component_handoff_retained_vec_capacity_slots: snapshot
                .liveness_component_handoff_retained_vec_capacity_slots,
            safety_certificate_handoff_peak_net_live_bytes: snapshot
                .safety_certificate_handoff_peak_net_live_bytes,
            safety_certificate_handoff_retained_vec_capacity_slots: snapshot
                .safety_certificate_handoff_retained_vec_capacity_slots,
            refinement_certificate_transfer_peak_net_live_bytes: snapshot
                .refinement_certificate_transfer_peak_net_live_bytes,
            refinement_certificate_transfer_output_vec_capacity_slots: snapshot
                .refinement_certificate_transfer_output_vec_capacity_slots,
        }),
        monitor_events: None,
    })
}

#[cfg(feature = "handoff-allocation")]
fn observe_monitor(
    case: &ResolvedCase,
    system: &str,
    id: &str,
) -> Result<(Observation, Vec<String>), String> {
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
    let mut monitor_events = Vec::new();
    let mut sink = |event: &fsl_command::command::MonitorEvent| {
        monitor_events.push(
            event
                .to_bytes()
                .map_err(|error| error.to_string())
                .and_then(|bytes| String::from_utf8(bytes).map_err(|error| error.to_string())),
        );
    };
    let start = Instant::now();
    let summary = fsl_command::command::monitor(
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
    )
    .map_err(|error| format!("{system}/{id} monitor request failed: {error}"))?;
    let monitor_events = monitor_events.into_iter().collect::<Result<Vec<_>, _>>()?;
    let request_wall_ns = start.elapsed().as_nanos();
    let returned_exit = i32::from(summary.exit_code);
    let bytes = summary
        .to_bytes()
        .map_err(|error| format!("encode {system}/{id} monitor summary: {error}"))?;
    let native_outcome_sha256 = sha256_bytes(&bytes);
    let native_outcome_json = String::from_utf8(bytes)
    .map_err(|error| format!("{system}/{id} monitor summary is not UTF-8: {error}"))?;
    let value = summary.as_value();
    Ok((Observation {
        case: format!("{system}/{id}"),
        command: case.command.as_str().to_owned(),
        measurement_scope: "native_monitor_request_through_canonical_summary".to_owned(),
        request_wall_ns,
        returned_exit,
        expected_manifest_exit: case.expected_exit,
        native_outcome_json_bytes: native_outcome_json.len(),
        native_outcome_sha256,
        native_outcome_json,
        request_error: None,
        typed_outcome_category: native_result_category(value),
        matches_manifest: returned_exit == case.expected_exit,
    }, monitor_events))
}

/// The published external analyze cases used for D-5 proof and refusal
/// output, fairness, multi-instance and refinement coverage.
#[cfg(feature = "handoff-allocation")]
pub const QSL_5067_HANDOFF_CASES: [(&str, &str); 11] = [
    ("lock", "analyze-served-strong-each"),
    ("lock", "analyze-served-weak-each"),
    ("rover", "state-graph-queries-run"),
    ("rover", "state-graph-queries-run-unique-path"),
    ("shop", "staged-client-charges-once"),
    ("shop", "refinement-charge-twice"),
    ("rover", "monitor-finite"),
    ("rover", "monitor-event-position"),
    ("rover", "safe-stop-monitor-late"),
    ("rover", "monitor-event-position-late"),
    ("rover", "monitor-watermark-backwards"),
];

/// Run every published analyze case that exercises the existing instrumented
/// model-check or refinement path.
#[cfg(feature = "handoff-allocation")]
pub fn observe_qsl_5067_handoff_suite(
    root: &Path,
) -> Result<Vec<HandoffProbeObservation>, String> {
    QSL_5067_HANDOFF_CASES
        .into_iter()
        .map(|(system, id)| observe_with_handoff_probe(root, system, id))
        .collect()
}

fn observe_resolved(
    case: &ResolvedCase,
    system: &str,
    id: &str,
    #[cfg(feature = "handoff-allocation")] probe: Option<
        std::sync::Arc<fsl_analyze::model_check::ModelCheckProbe>,
    >,
    #[cfg(not(feature = "handoff-allocation"))] _probe: Option<()>,
) -> Result<Observation, String> {
    let start = Instant::now();
    let result = invoke(
        case,
        #[cfg(feature = "handoff-allocation")]
        probe,
        #[cfg(not(feature = "handoff-allocation"))]
        None,
    )
    .ok_or_else(|| {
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
    let native_outcome_sha256 = sha256_bytes(native_outcome_json.as_bytes());
    Ok(Observation {
        case: format!("{system}/{id}"),
        command: case.command.as_str().to_owned(),
        measurement_scope: "native_request_intake_through_native_outcome_serialization".to_owned(),
        request_wall_ns,
        returned_exit,
        expected_manifest_exit: case.expected_exit,
        native_outcome_json_bytes: native_outcome_json.len(),
        native_outcome_sha256,
        native_outcome_json,
        request_error,
        typed_outcome_category,
        matches_manifest: returned_exit == case.expected_exit,
    })
}

fn sha256_bytes(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    Sha256::digest(bytes)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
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
    #[cfg(feature = "handoff-allocation")] probe: Option<
        std::sync::Arc<fsl_analyze::model_check::ModelCheckProbe>,
    >,
    #[cfg(not(feature = "handoff-allocation"))] _probe: Option<()>,
) -> Option<Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>>> {
    Some(match case.command {
        CommandKind::Analyze => {
            #[cfg(feature = "handoff-allocation")]
            if let Some(probe) = probe {
                fsl_command::command::analyze_with_handoff_probe(
                    &case.request,
                    &mut Supported,
                    &Cancel::new(),
                    probe,
                )
            } else {
                fsl_command::command::analyze(&case.request, &mut Supported, &Cancel::new())
            }
            #[cfg(not(feature = "handoff-allocation"))]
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
