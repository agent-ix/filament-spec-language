// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fresh-process A/A repeatability collection for published example requests.

use crate::external_examples::{self, Observation};
use crate::run_record::paired::{self, RepeatabilityPairInput, RepeatabilitySummary};
use crate::run_record::{ExecutionMode, IdentityMode, Instrumentation, Metric, WallScope};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Instant;

const SCHEMA: &str = "fsl-bench/example-campaign";
const VERSION: u16 = 1;
const PAIR_COUNT: usize = 5;

/// One counter-free, same-binary A/A campaign over selected example requests.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Campaign {
    /// Stable machine-readable campaign schema.
    pub schema: String,
    /// Version of this campaign envelope.
    pub version: u16,
    /// Interpretation boundary; this artifact is calibration only.
    pub interpretation: String,
    /// Environment and build identity captured outside all request intervals.
    pub metadata: CampaignMetadata,
    /// Each selected workload, retaining every round and negative.
    pub cases: Vec<CaseCampaign>,
}

/// Build, host, and competition metadata for the collector session.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CampaignMetadata {
    /// Current source checkout revision, observed at collection time.
    pub checkout_revision_observed: Metric<String>,
    /// SHA-256 digest of the executable launched for every arm.
    pub executable_sha256: Metric<String>,
    /// SHA-256 digest observed from the source lockfile at collection time.
    pub lockfile_sha256_observed: Metric<String>,
    /// Rust compiler version observed on the collection host.
    pub runtime_rustc_version_observed: Metric<String>,
    /// Compile-time debug/release mode of this executable.
    pub executable_profile: String,
    /// Operating system and kernel release.
    pub operating_system: Metric<String>,
    /// Processor model read from the host.
    pub cpu: Metric<String>,
    /// Other active build or benchmark clients.
    pub competing_clients: Metric<Vec<String>>,
}

/// One workload's source identity, raw observations, and descriptive summary.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CaseCampaign {
    /// Workload identifier as selected from the example manifest.
    pub case: String,
    /// Command family selected by the source manifest.
    pub command: String,
    /// Manifest exit oracle for this fixture.
    pub expected_manifest_exit: i32,
    /// Limit source used by this native call; request limits are bound by the request digest.
    pub limit_source: String,
    /// Revision of the examples checkout containing this request, not a
    /// transitive dependency attestation.
    pub examples_revision: Metric<String>,
    /// Relative request file selected by the manifest.
    pub request_path: String,
    /// Digest of the request file itself.
    pub request_sha256: Metric<String>,
    /// Digest of the manifest that supplied its command and exit oracle.
    pub manifest_sha256: Metric<String>,
    /// Seed declared in the request, or an explicit unavailable/not-applicable result.
    pub seed: Metric<u64>,
    /// Every A/A pair in alternating launch order.
    pub pairs: Vec<CampaignPair>,
    /// Descriptive repeatability summary; it does not qualify a route or speedup.
    pub summary: RepeatabilitySummary,
}

/// One alternating pair of two fresh processes running the same binary.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CampaignPair {
    /// Round number, starting at zero.
    pub round: usize,
    /// Actual process launch order for this pair.
    pub launch_order: [String; 2],
    /// First same-binary arm.
    pub arm_a: Trial,
    /// Second same-binary arm.
    pub arm_b: Trial,
    /// Exact equality of the complete canonical outcome JSON bytes.
    pub canonical_outcomes_equal: bool,
    /// Both runs returned their manifest exit and a typed outcome document.
    pub expected_outcome_completed: bool,
}

/// One external process observation, including collector and native intervals.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Trial {
    /// Stable observation id inside the campaign.
    pub observation_id: String,
    /// A or B; both arms are the same executable and arguments.
    pub arm: String,
    /// Expected exit resolved by the collector from the parent manifest.
    pub parent_expected_manifest_exit: i32,
    /// Whether the child's manifest agreed with the collector's resolution.
    pub child_expected_exit_matches_parent: Option<bool>,
    /// Explicit collector boundary for `collector_wall_ns`.
    pub measurement_scope: String,
    /// The full request, including native preparation and settlement, is enclosed.
    pub wall_scope: WallScope,
    /// Each observation is a new process serving one cold request.
    pub execution_mode: ExecutionMode,
    /// No semantic, route, allocation, or engine counters are enabled.
    pub instrumentation: Instrumentation,
    /// Exact/fingerprint identity selection is not observed by this probe.
    pub identity_mode: Metric<IdentityMode>,
    /// Whole-process wall from spawn through captured stdout, stderr, and exit.
    pub collector_wall_ns: u128,
    /// One-off native interval reported by the child, separate from collector wall.
    pub native_request_wall_ns: Option<u128>,
    /// Child's narrower request timing scope, separate from collector wall.
    pub native_measurement_scope: Option<String>,
    /// Expected manifest exit code, when the child returned an observation.
    pub expected_manifest_exit: Option<i32>,
    /// Actual native command exit code, when the child returned an observation.
    pub returned_exit: Option<i32>,
    /// Child process exit code, when a child process was started.
    pub process_exit_code: Option<i32>,
    /// Typed category supplied by the native command, when available.
    pub typed_outcome_category: Option<String>,
    /// Full canonical native result JSON, retained for exact parity checks.
    pub canonical_outcome_json: Option<String>,
    /// Exact bytes in `canonical_outcome_json`.
    pub canonical_outcome_bytes: Option<usize>,
    /// Whether the child process returned success after checking the manifest exit.
    pub process_succeeded: bool,
    /// Raw child standard error, including a refusal or censor diagnostic.
    pub stderr: String,
    /// Raw standard output when the child did not emit a parseable observation.
    pub unparsed_stdout: Option<String>,
    /// One-minute host load before this process.
    pub load_before: Metric<String>,
    /// One-minute host load after this process.
    pub load_after: Metric<String>,
    /// Whether this trial returned the expected manifest exit and typed result.
    pub expected_outcome_completed: bool,
}

#[derive(Clone, Debug)]
struct SelectedCase {
    system: String,
    id: String,
    root: PathBuf,
    control: bool,
}

/// Run a fresh-process A/A collection for the selected examples.
pub fn collect(
    examples_root: &Path,
    expected_examples_revision: &str,
    selected: &[(String, String)],
    pair_count: usize,
    refusal_root: Option<&Path>,
) -> Result<Campaign, String> {
    if pair_count < PAIR_COUNT || pair_count > 100 {
        return Err(format!("pair count must be in {PAIR_COUNT}..=100"));
    }
    if expected_examples_revision.len() != 40
        || !expected_examples_revision
            .bytes()
            .all(|byte| byte.is_ascii_hexdigit())
    {
        return Err("expected examples revision must be a full 40-digit SHA-1".to_owned());
    }
    let examples_revision = match git_revision(examples_root) {
        Metric::Observed { value } if value == expected_examples_revision => value,
        Metric::Observed { value } => {
            return Err(format!(
            "example source revision differs from expected {expected_examples_revision}: {value}"
        ))
        }
        Metric::Unavailable { reason } => {
            return Err(format!(
                "example campaign cannot verify its source revision: {reason}"
            ))
        }
        Metric::NotApplicable { .. } | Metric::NotMeasured { .. } => {
            return Err("example campaign source revision is not available".to_owned())
        }
    };
    ensure_clean_snapshot(examples_root)?;

    let mut cases = if selected.is_empty() {
        external_examples::CASES
            .into_iter()
            .chain([external_examples::ROVER_TUTORIAL])
            .map(|case| SelectedCase {
                system: case.system.to_owned(),
                id: case.id.to_owned(),
                root: examples_root.to_path_buf(),
                control: false,
            })
            .collect::<Vec<_>>()
    } else {
        selected
            .iter()
            .map(|(system, id)| SelectedCase {
                system: system.clone(),
                id: id.clone(),
                root: examples_root.to_path_buf(),
                control: false,
            })
            .collect()
    };
    if let Some(root) = refusal_root {
        cases.push(SelectedCase {
            system: "control".to_owned(),
            id: "invalid-json".to_owned(),
            root: root.to_path_buf(),
            control: true,
        });
    }
    if cases.is_empty() {
        return Err("example campaign needs at least one case".to_owned());
    }
    let mut identities = BTreeSet::new();
    for case in &cases {
        if !identities.insert((case.root.clone(), case.system.clone(), case.id.clone())) {
            return Err(format!(
                "duplicate example campaign case {}/{}",
                case.system, case.id
            ));
        }
    }

    let executable = std::env::current_exe()
        .map_err(|error| format!("resolve current probe executable: {error}"))?;
    let metadata = collect_metadata(&executable);
    let mut campaigns = Vec::with_capacity(cases.len());
    for selected_case in cases {
        campaigns.push(collect_case(
            &executable,
            selected_case,
            pair_count,
            &examples_revision,
        )?);
    }
    ensure_clean_snapshot(examples_root)?;
    if let Metric::Observed { value } = git_revision(examples_root) {
        if value != examples_revision {
            return Err(format!(
                "example source revision changed during collection: expected {examples_revision}, got {value}"
            ));
        }
    } else {
        return Err("example source revision unavailable at collection close".to_owned());
    }
    Ok(Campaign {
        schema: SCHEMA.to_owned(),
        version: VERSION,
        interpretation: "same-binary A/A repeatability and collector calibration only; no candidate comparison, route attestation, or speedup claim".to_owned(),
        metadata,
        cases: campaigns,
    })
}

fn collect_case(
    executable: &Path,
    selected: SelectedCase,
    pair_count: usize,
    verified_examples_revision: &str,
) -> Result<CaseCampaign, String> {
    let resolved = external_examples::resolve(&selected.root, &selected.system, &selected.id)?;
    if selected.control && resolved.expected_exit != 20 {
        return Err(format!(
            "refusal control {}/{} must declare expected exit 20, got {}",
            selected.system, selected.id, resolved.expected_exit
        ));
    }
    let examples_revision = if selected.control {
        Metric::Unavailable {
            reason: "temporary negative-control fixture has no published examples revision"
                .to_owned(),
        }
    } else {
        Metric::Observed {
            value: verified_examples_revision.to_owned(),
        }
    };
    let request_path = resolved
        .request
        .strip_prefix(selected.root.canonicalize().map_err(|error| {
            format!("resolve examples root {}: {error}", selected.root.display())
        })?)
        .map_err(|_| "resolved request escaped its examples root".to_owned())?
        .to_string_lossy()
        .into_owned();
    let request_sha256 = sha256(&resolved.request);
    let manifest_sha256 = sha256(
        &selected
            .root
            .join("examples")
            .join(&selected.system)
            .join("example.toml"),
    );
    let seed = request_seed(&resolved.request);
    let mut pairs = Vec::with_capacity(pair_count);
    let mut summary_inputs = Vec::with_capacity(pair_count);
    for round in 0..pair_count {
        let launch_order = if round % 2 == 0 {
            ["A", "B"]
        } else {
            ["B", "A"]
        };
        let first = run_trial(
            executable,
            &selected.root,
            &selected.system,
            &selected.id,
            resolved.expected_exit,
            round,
            launch_order[0],
        );
        let second = run_trial(
            executable,
            &selected.root,
            &selected.system,
            &selected.id,
            resolved.expected_exit,
            round,
            launch_order[1],
        );
        let (arm_a, arm_b) = if launch_order[0] == "A" {
            (first, second)
        } else {
            (second, first)
        };
        let canonical_outcomes_equal = matches!(
            (&arm_a.canonical_outcome_json, &arm_b.canonical_outcome_json),
            (Some(a), Some(b)) if a.as_bytes() == b.as_bytes()
        );
        let expected_outcome_completed =
            arm_a.expected_outcome_completed && arm_b.expected_outcome_completed;
        summary_inputs.push(RepeatabilityPairInput {
            arm_a_observation: arm_a.observation_id.clone(),
            arm_b_observation: arm_b.observation_id.clone(),
            arm_a_wall_ns: arm_a.collector_wall_ns,
            arm_b_wall_ns: arm_b.collector_wall_ns,
            expected_outcome_completed,
            canonical_outcomes_equal,
        });
        pairs.push(CampaignPair {
            round,
            launch_order: launch_order.map(str::to_owned),
            arm_a,
            arm_b,
            canonical_outcomes_equal,
            expected_outcome_completed,
        });
    }
    let summary = paired::summarize_repeatability(&summary_inputs).map_err(|error| {
        format!(
            "summarize {}/{} repeatability: {error:?}",
            selected.system, selected.id
        )
    })?;
    Ok(CaseCampaign {
        case: format!("{}/{}", selected.system, selected.id),
        command: resolved.command.as_str().to_owned(),
        expected_manifest_exit: resolved.expected_exit,
        limit_source: "request-file limits and native command defaults; no per-run override"
            .to_owned(),
        examples_revision,
        request_path,
        request_sha256,
        manifest_sha256,
        seed,
        pairs,
        summary,
    })
}

fn run_trial(
    executable: &Path,
    examples_root: &Path,
    system: &str,
    id: &str,
    parent_expected_exit: i32,
    round: usize,
    arm: &str,
) -> Trial {
    let observation_id = format!("{system}-{id}-{round}-{arm}");
    let load_before = load_average();
    let start = Instant::now();
    let output = Command::new(executable)
        .arg("example-observation")
        .arg(system)
        .arg(id)
        .arg(examples_root)
        .output();
    let collector_wall_ns = start.elapsed().as_nanos();
    let load_after = load_average();
    let output = match output {
        Ok(output) => output,
        Err(error) => {
            return Trial {
                observation_id,
                arm: arm.to_owned(),
                parent_expected_manifest_exit: parent_expected_exit,
                child_expected_exit_matches_parent: None,
                measurement_scope: collector_scope(),
                wall_scope: WallScope::CompleteRequest,
                execution_mode: ExecutionMode::FreshProcessColdRequest,
                instrumentation: Instrumentation::CounterFree,
                identity_mode: Metric::NotMeasured {
                    reason: "example observer does not report identity mode".to_owned(),
                },
                collector_wall_ns,
                native_request_wall_ns: None,
                native_measurement_scope: None,
                expected_manifest_exit: None,
                returned_exit: None,
                process_exit_code: None,
                typed_outcome_category: None,
                canonical_outcome_json: None,
                canonical_outcome_bytes: None,
                process_succeeded: false,
                stderr: format!("spawn child probe: {error}"),
                unparsed_stdout: None,
                load_before,
                load_after,
                expected_outcome_completed: false,
            };
        }
    };
    trial_from_output(
        observation_id,
        arm,
        parent_expected_exit,
        collector_wall_ns,
        load_before,
        load_after,
        output,
    )
}

fn trial_from_output(
    observation_id: String,
    arm: &str,
    parent_expected_exit: i32,
    collector_wall_ns: u128,
    load_before: Metric<String>,
    load_after: Metric<String>,
    output: Output,
) -> Trial {
    let process_succeeded = output.status.success();
    let process_exit_code = output.status.code();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let parsed = serde_json::from_slice::<Observation>(&output.stdout).ok();
    let unparsed_stdout = parsed
        .is_none()
        .then(|| String::from_utf8_lossy(&output.stdout).into_owned());
    let native_request_wall_ns = parsed
        .as_ref()
        .map(|observation| observation.request_wall_ns);
    let native_measurement_scope = parsed
        .as_ref()
        .map(|observation| observation.measurement_scope.clone());
    let expected_manifest_exit = parsed
        .as_ref()
        .map(|observation| observation.expected_manifest_exit);
    let child_expected_exit_matches_parent = expected_manifest_exit
        .map(|child_expected_exit| child_expected_exit == parent_expected_exit);
    let returned_exit = parsed.as_ref().map(|observation| observation.returned_exit);
    let typed_outcome_category = parsed
        .as_ref()
        .and_then(|observation| observation.typed_outcome_category.clone());
    let canonical_outcome_json = parsed
        .as_ref()
        .map(|observation| observation.native_outcome_json.clone());
    let canonical_outcome_bytes = parsed
        .as_ref()
        .map(|observation| observation.native_outcome_json_bytes);
    let expected_outcome_completed = parsed.as_ref().is_some_and(|observation| {
        process_succeeded
            && observation.matches_manifest
            && child_expected_exit_matches_parent == Some(true)
            && matches!(
                observation.typed_outcome_category.as_deref(),
                Some("success" | "violation")
            )
    });
    Trial {
        observation_id,
        arm: arm.to_owned(),
        parent_expected_manifest_exit: parent_expected_exit,
        child_expected_exit_matches_parent,
        measurement_scope: collector_scope(),
        wall_scope: WallScope::CompleteRequest,
        execution_mode: ExecutionMode::FreshProcessColdRequest,
        instrumentation: Instrumentation::CounterFree,
        identity_mode: Metric::NotMeasured {
            reason: "example observer does not report identity mode".to_owned(),
        },
        collector_wall_ns,
        native_request_wall_ns,
        native_measurement_scope,
        expected_manifest_exit,
        returned_exit,
        process_exit_code,
        typed_outcome_category,
        canonical_outcome_json,
        canonical_outcome_bytes,
        process_succeeded,
        stderr,
        unparsed_stdout,
        load_before,
        load_after,
        expected_outcome_completed,
    }
}

fn collector_scope() -> String {
    "fresh_process_spawn_through_native_outcome_and_probe_envelope_stdout_capture_and_exit"
        .to_owned()
}

fn collect_metadata(executable: &Path) -> CampaignMetadata {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    CampaignMetadata {
        checkout_revision_observed: git_revision(manifest),
        executable_sha256: sha256(executable),
        lockfile_sha256_observed: sha256(&manifest.join("../Cargo.lock")),
        runtime_rustc_version_observed: command_text("rustc", &["--version"]),
        executable_profile: if cfg!(debug_assertions) {
            "debug".to_owned()
        } else {
            "release".to_owned()
        },
        operating_system: command_text("uname", &["-sr"]),
        cpu: cpu_model(),
        competing_clients: Metric::Unavailable {
            reason: "the probe cannot inspect the host build queue or other client activity"
                .to_owned(),
        },
    }
}

fn git_revision(path: &Path) -> Metric<String> {
    command_text_at("git", &["rev-parse", "HEAD"], path)
}

fn ensure_clean_snapshot(path: &Path) -> Result<(), String> {
    let output = Command::new("git")
        .arg("status")
        .arg("--porcelain")
        .arg("--untracked-files=all")
        .current_dir(path)
        .output()
        .map_err(|error| format!("check examples snapshot cleanliness: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "check examples snapshot cleanliness exited {:?}",
            output.status.code()
        ));
    }
    if !output.stdout.is_empty() {
        return Err("example snapshot must be clean before campaign collection".to_owned());
    }
    Ok(())
}

fn sha256(path: &Path) -> Metric<String> {
    let path = path.to_string_lossy();
    match command_text("sha256sum", &[path.as_ref()]) {
        Metric::Observed { value } => value
            .split_whitespace()
            .next()
            .map(|digest| Metric::Observed {
                value: digest.to_owned(),
            })
            .unwrap_or_else(|| Metric::Unavailable {
                reason: "sha256sum returned no digest".to_owned(),
            }),
        Metric::NotApplicable { reason } => Metric::NotApplicable { reason },
        Metric::NotMeasured { reason } => Metric::NotMeasured { reason },
        Metric::Unavailable { reason } => Metric::Unavailable { reason },
    }
}

fn command_text(program: &str, args: &[&str]) -> Metric<String> {
    command_text_at(program, args, Path::new("."))
}

fn command_text_at(program: &str, args: &[&str], directory: &Path) -> Metric<String> {
    match Command::new(program)
        .args(args)
        .current_dir(directory)
        .output()
    {
        Ok(output) if output.status.success() => Metric::Observed {
            value: String::from_utf8_lossy(&output.stdout).trim().to_owned(),
        },
        Ok(output) => Metric::Unavailable {
            reason: format!("{program} exited {:?}", output.status.code()),
        },
        Err(error) => Metric::Unavailable {
            reason: format!("run {program}: {error}"),
        },
    }
}

fn cpu_model() -> Metric<String> {
    match std::fs::read_to_string("/proc/cpuinfo") {
        Ok(contents) => contents
            .lines()
            .find_map(|line| line.strip_prefix("model name\t: "))
            .map(|name| Metric::Observed {
                value: name.to_owned(),
            })
            .unwrap_or_else(|| Metric::Unavailable {
                reason: "no model name in /proc/cpuinfo".to_owned(),
            }),
        Err(error) => Metric::Unavailable {
            reason: format!("read /proc/cpuinfo: {error}"),
        },
    }
}

fn load_average() -> Metric<String> {
    match std::fs::read_to_string("/proc/loadavg") {
        Ok(contents) => contents
            .split_whitespace()
            .next()
            .map(|load| Metric::Observed {
                value: load.to_owned(),
            })
            .unwrap_or_else(|| Metric::Unavailable {
                reason: "/proc/loadavg had no one-minute value".to_owned(),
            }),
        Err(error) => Metric::Unavailable {
            reason: format!("read /proc/loadavg: {error}"),
        },
    }
}

fn request_seed(path: &Path) -> Metric<u64> {
    let bytes = match std::fs::read(path) {
        Ok(bytes) => bytes,
        Err(error) => {
            return Metric::Unavailable {
                reason: format!("read request seed: {error}"),
            }
        }
    };
    let value: serde_json::Value = match serde_json::from_slice(&bytes) {
        Ok(value) => value,
        Err(error) => {
            return Metric::Unavailable {
                reason: format!("parse request seed: {error}"),
            }
        }
    };
    let mut seeds = Vec::new();
    collect_seed_values(&value, &mut seeds);
    match seeds.as_slice() {
        [] => Metric::NotApplicable {
            reason: "request JSON contains no seed field".to_owned(),
        },
        [Some(seed)] => Metric::Observed { value: *seed },
        [None] => Metric::Unavailable {
            reason: "request seed is not an unsigned 64-bit integer".to_owned(),
        },
        _ => Metric::Unavailable {
            reason: "request contains multiple seed fields".to_owned(),
        },
    }
}

fn collect_seed_values(value: &serde_json::Value, seeds: &mut Vec<Option<u64>>) {
    match value {
        serde_json::Value::Object(object) => {
            for (key, value) in object {
                if key == "seed" {
                    seeds.push(value.as_u64());
                }
                collect_seed_values(value, seeds);
            }
        }
        serde_json::Value::Array(values) => {
            for value in values {
                collect_seed_values(value, seeds);
            }
        }
        serde_json::Value::Null
        | serde_json::Value::Bool(_)
        | serde_json::Value::Number(_)
        | serde_json::Value::String(_) => {}
    }
}
