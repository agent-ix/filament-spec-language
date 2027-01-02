// SPDX-License-Identifier: AGPL-3.0-or-later
//! External measurements through the public Driver CLI.

use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::Digest;
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

pub mod early;
mod route_receipt;
pub mod scorecard;

/// One public `fsl analyze` executable and its expected executed route.
#[derive(Clone, Debug)]
pub struct ProductCommand {
    /// Product executable, normally the installed Driver `fsl` binary.
    pub executable: PathBuf,
    /// Backend that every returned item must name as its execution route.
    pub expected_backend: String,
    /// Execution class required by a strict row. `None` accepts any explicitly reported class.
    pub expected_execution_class: Option<ProductExecutionClass>,
    /// Expected process exit code for a completed workload.
    pub expected_exit_code: i32,
}

/// One full-request observation from a fresh product process.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ProductObservation {
    /// Observation label: `baseline`/`candidate` for paired campaigns, or `observation` standalone.
    pub side: String,
    /// Scorecard or one-shot row identity, present for standalone observations.
    pub row_id: Option<String>,
    /// Counterbalanced round, starting at zero.
    pub round: usize,
    /// Product executable path supplied by the caller.
    pub executable: PathBuf,
    /// Product-reported build identity collected outside the timed interval.
    pub product_version: Option<String>,
    /// SHA-256 of the exact executable file collected outside the timed interval.
    pub executable_sha256: Option<String>,
    /// Host operating-system identity.
    pub host_os: String,
    /// Host processor model when the host exposes it.
    pub host_cpu: Option<String>,
    /// One-minute load before the product process.
    pub load_before: Option<String>,
    /// One-minute load after the product process.
    pub load_after: Option<String>,
    /// Complete process wall from spawn through captured output and exit.
    pub wall_ns: u128,
    /// Highest product-child RSS sample observed while it was live, in bytes.
    /// This is a lower bound because a short-lived peak can fall between samples.
    pub sampled_peak_rss_lower_bound_bytes: Option<u64>,
    /// Linux per-child `ru_maxrss` from GNU time's `%M` format, in bytes.
    /// This is absent on non-Linux hosts or when GNU time did not record a value.
    pub linux_os_reported_peak_rss_bytes: Option<u64>,
    /// Process exit status, including timeout termination.
    pub exit_code: Option<i32>,
    /// Exit code required by this scorecard row.
    pub expected_exit_code: i32,
    /// Actual backend labels read from each result item.
    pub observed_backends: Vec<String>,
    /// Per-item evidence decoded from the public outcome and Driver route sidecar.
    pub route_evidence: Vec<ProductRouteEvidence>,
    /// Whether all expected item routes executed without a fallback.
    pub route_qualified: bool,
    /// Whether the product emitted a parseable analysis outcome.
    pub outcome_present: bool,
    /// Whether the typed outcome document was written to standard error.
    pub outcome_from_stderr: bool,
    /// Whether every item is a complete hold. Refutations are terminal observations but do not
    /// qualify as complete closure rows.
    pub complete_result: bool,
    /// Whether every item settled as either a complete hold or a refuted claim.
    pub settled_result: bool,
    /// Whether the process returned the expected exit code.
    pub expected_exit: bool,
    /// Complete captured standard output.
    pub stdout: String,
    /// Complete captured standard error.
    pub stderr: String,
    /// Typed reason the row cannot qualify, if any.
    pub refusal: Option<String>,
    #[serde(skip)]
    semantic_outcome: Option<Value>,
}

/// Route and search evidence published for one requested analysis item.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ProductRouteEvidence {
    /// Request item index, when the product emitted one.
    pub request_index: Option<u64>,
    /// Backend the campaign expected for this request item.
    pub requested_backend: String,
    /// Execution class explicitly requested by this row, if any.
    pub requested_execution_class: Option<ProductExecutionClass>,
    /// Human-readable claim name, when present.
    pub claim_name: Option<String>,
    /// Backend that settled the item.
    pub backend: Option<String>,
    /// Product-reported exploration method (for example `exploration`).
    pub exploration_method: Option<String>,
    /// Product-reported stop or result cause, when the item settled without a complete result.
    pub result_cause: Option<Value>,
    /// Executed class from the terminal Driver route observation, or `not_exposed`.
    pub execution_class: ProductExecutionClass,
    /// Ordered-discovery probe details supplied by the terminal Driver observation.
    #[serde(default)]
    pub ordered_discovery: Option<ProductOrderedDiscoveryEvidence>,
    /// Product-reported predicate method; certificate identity is not a route signal.
    pub predicate_method: Option<String>,
    /// Number of distinct states discovered, when the route reports it.
    pub discovered_states: Option<u64>,
    /// Number of transitions discovered, when the route reports it.
    pub transitions: Option<u64>,
    /// Typed refusal details when the requested route did not execute.
    pub typed_decline: Option<ProductRouteDecline>,
}

/// Per-item evidence emitted by the ordered-discovery producer probe.
#[derive(Clone, Debug, Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct ProductOrderedDiscoveryEvidence {
    /// Whether discovery completed exhaustively. `None` is a legacy complete
    /// v1 receipt; false receipts carry truthful prefix totals.
    pub completed: Option<bool>,
    /// Whether scalar-specialized iteration was selected.
    pub scalar_specialized: Option<bool>,
    /// Whether any attempted or completed row visit used direct delivery.
    pub direct: Option<bool>,
    /// Whether any attempted or completed row visit used staged delivery.
    pub staged: Option<bool>,
    /// Delivery mode reported by the producer (`direct`, `staged`, or `mixed`).
    pub delivery: Option<ProductOrderedDelivery>,
    /// Stride of a relation row in bytes.
    pub row_stride_bytes: Option<u64>,
    /// Number of meaningful bits in a relation row.
    pub row_bits: Option<u64>,
    /// Product identity reported by the producer.
    pub product: Option<ProductOrderedProduct>,
    /// State-store mode reported by the producer.
    pub storage: Option<ProductOrderedStorage>,
    /// Worker count reported by the producer.
    pub workers: Option<u64>,
    /// C2 positions retained at the reported prefix.
    pub states: Option<u64>,
    /// Candidate positions from completed C3 expansion summaries.
    pub positions: Option<u64>,
    /// Successfully published transitions at the reported prefix.
    pub transitions: Option<u64>,
}

/// Delivery path reported by the ordered-discovery probe.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ProductOrderedDelivery {
    /// Rows were consumed directly from the producer.
    Direct,
    /// Rows were staged before consumption.
    Staged,
    /// Both direct and staged delivery occurred.
    Mixed,
}

/// Product identity reported by the ordered-discovery probe.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ProductOrderedProduct {
    /// The model-row product was used.
    ModelRow,
}

/// Storage mode reported by the ordered-discovery probe.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ProductOrderedStorage {
    /// All states remained in memory.
    Memory,
    /// The run used storage configured to spill when needed.
    SpillCapable,
}

/// Public execution class, or the explicit absence of enough route evidence.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ProductExecutionClass {
    /// General explicit-state exploration route.
    General,
    /// Compiled execution route.
    Compiled,
    /// A route whose public evidence shows both general and compiled execution.
    Mixed,
    /// The route ran but the public outcome did not expose its execution class.
    NotExposed,
    /// No route ran because request admission or earlier analysis refused.
    NotRun,
}

/// Typed refusal for a route that was requested but did not run.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ProductRouteDecline {
    /// Public diagnostic code.
    pub code: Option<String>,
    /// Stable diagnostic cause, when supplied.
    pub cause: Option<String>,
    /// Human-readable diagnostic message.
    pub message: Option<String>,
}

/// One matched baseline/candidate scorecard row.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ProductCampaign {
    /// Stable workload identity supplied by the scorecard caller.
    pub row_id: String,
    /// Original request path named by the scorecard row.
    pub request_path: PathBuf,
    /// SHA-256 of the immutable request bytes used by both arms.
    pub request_sha256: String,
    /// Number of complete counterbalanced pairs requested.
    pub requested_pairs: usize,
    /// Every process observation, including route, result and timeout negatives.
    pub observations: Vec<ProductObservation>,
    /// Baseline median complete-request wall in nanoseconds.
    pub baseline_median_ns: Option<u128>,
    /// Candidate median complete-request wall in nanoseconds.
    pub candidate_median_ns: Option<u128>,
    /// Baseline interquartile range in nanoseconds.
    pub baseline_iqr_ns: Option<u128>,
    /// Candidate interquartile range in nanoseconds.
    pub candidate_iqr_ns: Option<u128>,
    /// Largest side's relative median absolute deviation in parts per million.
    pub session_noise_ppm: Option<u32>,
    /// Whether the candidate's median improvement exceeds same-session noise.
    pub faster_beyond_noise: bool,
    /// Candidate divided by baseline median, as a decimal string.
    pub candidate_to_baseline: Option<String>,
    /// Whether every process completed, all routes/results qualified, and outcomes match.
    pub qualified: bool,
    /// Reasons this row failed qualification.
    pub failures: Vec<String>,
}

/// One TLC process and its expected exit status.
#[derive(Clone, Debug)]
pub struct TlcCommand {
    /// Executable that starts the reference checker, such as `docker`.
    pub executable: PathBuf,
    /// Arguments passed to the executable without shell splitting.
    pub arguments: Vec<String>,
    /// Exit status expected for this selected TLC property set.
    pub expected_exit_code: i32,
}

/// One TLC reference run for a corpus model.
#[derive(Clone, Debug, Serialize)]
pub struct TlcObservation {
    /// Stable model identity supplied by the caller.
    pub row_id: String,
    /// Reference route used for the row.
    pub route: &'static str,
    /// Executable used to start TLC.
    pub executable: PathBuf,
    /// Arguments passed to the executable.
    pub arguments: Vec<String>,
    /// Complete external invocation wall time, including process output capture.
    pub wall_ns: u128,
    /// Process exit status.
    pub exit_code: Option<i32>,
    /// Exit status required by this reference row.
    pub expected_exit_code: i32,
    /// TLC's generated-state count, when present in its output.
    pub generated_states: Option<u64>,
    /// TLC's distinct-state count, when present in its output.
    pub distinct_states: Option<u64>,
    /// Container memory peak emitted by a caller's cgroup measurement wrapper.
    pub container_peak_memory_bytes: Option<u64>,
    /// Whether TLC reported that the model check completed without a violation.
    pub completed_without_violation: bool,
    /// Complete captured standard output.
    pub stdout: String,
    /// Complete captured standard error.
    pub stderr: String,
    /// Typed reason the run did not match its expected reference result.
    pub refusal: Option<String>,
}

/// Run one bounded TLC reference command and parse its state counts.
pub fn run_tlc_reference(
    row_id: impl Into<String>,
    command: &TlcCommand,
    timeout: Duration,
) -> io::Result<TlcObservation> {
    let output_dir = tempfile::tempdir()?;
    let stdout_path = output_dir.path().join("stdout");
    let stderr_path = output_dir.path().join("stderr");
    let stdout_file = File::create(&stdout_path)?;
    let stderr_file = File::create(&stderr_path)?;
    let start = Instant::now();
    let mut child = Command::new(&command.executable)
        .args(&command.arguments)
        .stdin(Stdio::null())
        .stdout(Stdio::from(stdout_file))
        .stderr(Stdio::from(stderr_file))
        .spawn()?;
    let deadline = start + timeout;
    let mut timed_out = false;
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if Instant::now() >= deadline {
            timed_out = true;
            let _ = child.kill();
            break child.wait()?;
        }
        std::thread::yield_now();
    };
    let wall_ns = start.elapsed().as_nanos();
    let stdout = fs::read_to_string(&stdout_path)?;
    let stderr = fs::read_to_string(&stderr_path)?;
    let exit_code = status.code();
    let (generated_states, distinct_states) = parse_tlc_state_counts(&stdout);
    let container_peak_memory_bytes = stdout.lines().find_map(|line| {
        line.strip_prefix("container_memory_peak_bytes=")?
            .trim()
            .parse::<u64>()
            .ok()
    });
    let completed_without_violation = stdout.contains("Model checking completed.")
        && !stdout.contains("Error: Invariant")
        && !stdout.contains("Error: Temporal property");
    let refusal = if timed_out {
        Some("TLC reference timed out".to_owned())
    } else if exit_code != Some(command.expected_exit_code) {
        Some(format!(
            "expected TLC exit {}, observed {:?}",
            command.expected_exit_code, exit_code
        ))
    } else if generated_states.is_none() || distinct_states.is_none() {
        Some("TLC output lacks generated and distinct state counts".to_owned())
    } else {
        None
    };

    Ok(TlcObservation {
        row_id: row_id.into(),
        route: "tlc",
        executable: command.executable.clone(),
        arguments: command.arguments.clone(),
        wall_ns,
        exit_code,
        expected_exit_code: command.expected_exit_code,
        generated_states,
        distinct_states,
        container_peak_memory_bytes,
        completed_without_violation,
        stdout,
        stderr,
        refusal,
    })
}

fn parse_tlc_state_counts(output: &str) -> (Option<u64>, Option<u64>) {
    output
        .lines()
        .find_map(|line| {
            let mut words = line.split_whitespace();
            let generated = words.next()?.trim_end_matches(',').parse::<u64>().ok()?;
            if words.next()? != "states" || words.next()? != "generated," {
                return None;
            }
            let distinct = words.next()?.parse::<u64>().ok()?;
            (words.next()? == "distinct" && words.next()? == "states")
                .then_some((Some(generated), Some(distinct)))
        })
        .unwrap_or((None, None))
}

/// Run one matched complete-request row through two product executables.
///
/// Each arm is a fresh process. Arms alternate order to reduce drift. The
/// returned row retains all failed and incomplete observations. A row
/// qualifies only when every process completed at its declared exit code,
/// every item names its expected executed backend, both sides returned a
/// complete analysis outcome, and all semantic results agree.
#[allow(clippy::too_many_arguments)]
pub fn compare_product_requests(
    row_id: impl Into<String>,
    baseline: &ProductCommand,
    candidate: &ProductCommand,
    request: &Path,
    pairs: usize,
    timeout: Duration,
) -> io::Result<ProductCampaign> {
    let request_bytes = fs::read(request)?;
    let item_count = requested_item_count(&request_bytes)?;
    let request_sha256 = format!("{:x}", sha2::Sha256::digest(&request_bytes));
    let request_parent = request
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut frozen_request = tempfile::NamedTempFile::new_in(request_parent)?;
    frozen_request.write_all(&request_bytes)?;
    let mut observations = Vec::with_capacity(pairs.saturating_mul(2));
    for round in 0..pairs {
        let order = if round % 2 == 0 {
            [("baseline", baseline), ("candidate", candidate)]
        } else {
            [("candidate", candidate), ("baseline", baseline)]
        };
        for (side, product) in order {
            observations.push(run_product(
                side,
                round,
                product,
                frozen_request.path(),
                Some(item_count),
                timeout,
            )?);
        }
    }

    let mut campaign = ProductCampaign {
        row_id: row_id.into(),
        request_path: request.to_owned(),
        request_sha256,
        requested_pairs: pairs,
        observations,
        baseline_median_ns: None,
        candidate_median_ns: None,
        baseline_iqr_ns: None,
        candidate_iqr_ns: None,
        session_noise_ppm: None,
        faster_beyond_noise: false,
        candidate_to_baseline: None,
        qualified: false,
        failures: Vec::new(),
    };
    evaluate_campaign(&mut campaign, |candidate, baseline, _noise| {
        (!meets_median_target(candidate, baseline))
            .then_some("candidate median exceeds the live baseline median")
    });
    Ok(campaign)
}

fn evaluate_campaign(
    campaign: &mut ProductCampaign,
    timing_failure: impl FnOnce(u128, u128, u32) -> Option<&'static str>,
) {
    let pairs = campaign.requested_pairs;
    let observations = &campaign.observations;
    let baseline_times = eligible_times(observations, "baseline");
    let candidate_times = eligible_times(observations, "candidate");
    let baseline_median_ns = median(&baseline_times);
    let candidate_median_ns = median(&candidate_times);
    let baseline_iqr_ns = interquartile_range(&baseline_times);
    let candidate_iqr_ns = interquartile_range(&candidate_times);
    let session_noise_ppm = baseline_median_ns
        .zip(candidate_median_ns)
        .map(|(base, cand)| {
            relative_mad_ppm(&baseline_times, base).max(relative_mad_ppm(&candidate_times, cand))
        });
    let faster_beyond_noise = baseline_median_ns
        .zip(candidate_median_ns)
        .zip(session_noise_ppm)
        .is_some_and(|((base, cand), noise)| {
            cand < base
                && (base - cand).saturating_mul(1_000_000) > base.saturating_mul(u128::from(noise))
        });
    let candidate_to_baseline = baseline_median_ns
        .zip(candidate_median_ns)
        .map(|(base, cand)| {
            if base == 0 {
                "undefined-zero-baseline".to_owned()
            } else {
                format!("{:.9}", cand as f64 / base as f64)
            }
        });

    let mut failures = Vec::new();
    if pairs < 5 {
        failures.push("fewer than five counterbalanced pairs".to_owned());
    }
    if observations.len() != pairs.saturating_mul(2) {
        failures.push("one or more process observations could not be collected".to_owned());
    }
    for observation in observations {
        if let Some(reason) = &observation.refusal {
            failures.push(format!(
                "{} round {}: {reason}",
                observation.side, observation.round
            ));
        }
    }
    if observations
        .iter()
        .any(|observation| !observation.route_qualified)
    {
        failures.push("missing route evidence or fallback execution".to_owned());
    }
    if observations
        .iter()
        .any(|observation| !observation.outcome_present)
    {
        failures.push("missing complete product outcome".to_owned());
    }
    if observations
        .iter()
        .any(|observation| !observation.complete_result)
    {
        failures.push(
            "one or more product outcomes contain an incomplete or unsupported item".to_owned(),
        );
    }
    if observations
        .iter()
        .any(|observation| observation.sampled_peak_rss_lower_bound_bytes.is_none())
    {
        failures.push(
            "sampled RSS lower bound is unavailable for one or more product processes".to_owned(),
        );
    }
    if observations
        .iter()
        .any(|observation| observation.product_version.is_none())
    {
        failures.push("product build identity is unavailable".to_owned());
    }
    if observations
        .iter()
        .any(|observation| observation.executable_sha256.is_none())
    {
        failures.push("product executable digest is unavailable".to_owned());
    }
    if outcomes_differ(observations) {
        failures.push("baseline and candidate semantic outcomes differ".to_owned());
    }
    match (candidate_median_ns, baseline_median_ns, session_noise_ppm) {
        (Some(candidate @ 1..), Some(baseline @ 1..), Some(noise)) => {
            if let Some(reason) = timing_failure(candidate, baseline, noise) {
                failures.push(reason.to_owned());
            }
        }
        _ => failures.push("no valid positive paired wall distribution".to_owned()),
    }

    campaign.baseline_median_ns = baseline_median_ns;
    campaign.candidate_median_ns = candidate_median_ns;
    campaign.baseline_iqr_ns = baseline_iqr_ns;
    campaign.candidate_iqr_ns = candidate_iqr_ns;
    campaign.session_noise_ppm = session_noise_ppm;
    campaign.faster_beyond_noise = faster_beyond_noise;
    campaign.candidate_to_baseline = candidate_to_baseline;
    campaign.failures.extend(failures);
    campaign.qualified = campaign.failures.is_empty();
}

/// Observe one fresh public product request without establishing an A/B row.
///
/// This mode is for early evidence and route discovery; it records the same
/// process and route fields as a paired campaign but makes no speed claim.
pub fn observe_product_request(
    row_id: impl Into<String>,
    product: &ProductCommand,
    request: &Path,
    timeout: Duration,
) -> io::Result<ProductObservation> {
    let mut observation = run_product("observation", 0, product, request, None, timeout)?;
    observation.row_id = Some(row_id.into());
    Ok(observation)
}

fn eligible_times(observations: &[ProductObservation], side: &str) -> Vec<u128> {
    observations
        .iter()
        .filter(|observation| {
            observation.side == side
                && observation.route_qualified
                && observation.outcome_present
                && observation.complete_result
                && observation.expected_exit
        })
        .map(|observation| observation.wall_ns)
        .collect()
}

fn median(values: &[u128]) -> Option<u128> {
    if values.is_empty() {
        return None;
    }
    let mut sorted = values.to_vec();
    sorted.sort_unstable();
    Some(sorted[sorted.len() / 2])
}

fn interquartile_range(values: &[u128]) -> Option<u128> {
    if values.len() < 2 {
        return None;
    }
    let mut sorted = values.to_vec();
    sorted.sort_unstable();
    let lower = sorted[(sorted.len() - 1) / 4];
    let upper = sorted[(3 * (sorted.len() - 1)) / 4];
    Some(upper - lower)
}

fn meets_median_target(candidate: u128, baseline: u128) -> bool {
    candidate <= baseline
}

fn relative_mad_ppm(values: &[u128], median_value: u128) -> u32 {
    if median_value == 0 || values.is_empty() {
        return u32::MAX;
    }
    let deviations: Vec<_> = values
        .iter()
        .map(|value| value.abs_diff(median_value))
        .collect();
    let mad = median(&deviations).unwrap_or(u128::MAX);
    u32::try_from(mad.saturating_mul(1_000_000) / median_value).unwrap_or(u32::MAX)
}

fn outcomes_differ(observations: &[ProductObservation]) -> bool {
    let mut expected = None;
    for observation in observations {
        let Some(outcome) = &observation.semantic_outcome else {
            return true;
        };
        match &expected {
            Some(first) if *first != outcome => return true,
            None => expected = Some(outcome),
            _ => {}
        }
    }
    expected.is_none()
}

struct ProductCapture {
    load_before: Option<String>,
    load_after: Option<String>,
    wall_ns: u128,
    sampled_peak_rss_lower_bound_bytes: Option<u64>,
    linux_os_reported_peak_rss_bytes: Option<u64>,
    exit_code: Option<i32>,
    timed_out: bool,
    stdout_bytes: Vec<u8>,
    stderr_bytes: Vec<u8>,
}

fn capture_product(
    executable: &Path,
    arguments: &[&OsStr],
    timeout: Duration,
) -> io::Result<ProductCapture> {
    let output_dir = tempfile::tempdir()?;
    let stdout_path = output_dir.path().join("stdout");
    let stderr_path = output_dir.path().join("stderr");
    #[cfg(target_os = "linux")]
    let resource_usage_path = output_dir.path().join("max-rss-kib");
    let stdout_file = File::create(&stdout_path)?;
    let stderr_file = File::create(&stderr_path)?;
    #[cfg(target_os = "linux")]
    let mut command = {
        use std::os::unix::process::CommandExt;

        let mut command = Command::new("/usr/bin/time");
        command
            .arg("-q")
            .arg("-o")
            .arg(&resource_usage_path)
            .arg("-f")
            .arg("%M")
            .arg("--")
            .arg(executable);
        command.process_group(0);
        command
    };
    #[cfg(not(target_os = "linux"))]
    let mut command = Command::new(executable);
    command
        .args(arguments)
        .stdin(Stdio::null())
        .stdout(Stdio::from(stdout_file))
        .stderr(Stdio::from(stderr_file));

    let load_before = load_average();
    let start = Instant::now();
    let deadline = start.checked_add(timeout).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "product timeout exceeds clock range",
        )
    })?;
    let mut child = command.spawn()?;
    let child_id = child.id();
    let initial_rss_bytes = product_process_id(child_id)
        .and_then(process_memory)
        .map(|(rss_bytes, _)| rss_bytes)
        .unwrap_or_default();
    let sampled_peak_rss_lower_bound_bytes = Arc::new(AtomicU64::new(initial_rss_bytes));
    let sampling = Arc::clone(&sampled_peak_rss_lower_bound_bytes);
    let sampling_done = Arc::new(AtomicBool::new(false));
    let monitor_done = Arc::clone(&sampling_done);
    let monitor = std::thread::Builder::new()
        .name("product-rss-sampler".to_owned())
        .spawn(move || {
            while !monitor_done.load(Ordering::Acquire) {
                if let Some((rss, _)) = product_process_id(child_id).and_then(process_memory) {
                    sampling.fetch_max(rss, Ordering::Relaxed);
                }
                std::thread::park_timeout(Duration::from_millis(1));
            }
        })?;
    let (status, timed_out) = wait_product_child(&mut child, child_id, deadline)?;
    let wall_ns = start.elapsed().as_nanos();
    sampling_done.store(true, Ordering::Release);
    monitor.thread().unpark();
    monitor
        .join()
        .map_err(|_| io::Error::other("product RSS sampler panicked"))?;
    let sampled_peak_rss_lower_bound_bytes =
        match sampled_peak_rss_lower_bound_bytes.load(Ordering::Relaxed) {
            0 => None,
            bytes => Some(bytes),
        };
    #[cfg(target_os = "linux")]
    let linux_os_reported_peak_rss_bytes = fs::read_to_string(&resource_usage_path)
        .ok()
        .and_then(|text| parse_linux_time_peak_rss(&text));
    #[cfg(not(target_os = "linux"))]
    let linux_os_reported_peak_rss_bytes = None;
    Ok(ProductCapture {
        load_before,
        load_after: load_average(),
        wall_ns,
        sampled_peak_rss_lower_bound_bytes,
        linux_os_reported_peak_rss_bytes,
        exit_code: status.code(),
        timed_out,
        stdout_bytes: fs::read(&stdout_path)?,
        stderr_bytes: fs::read(&stderr_path)?,
    })
}

fn run_product(
    side: &str,
    round: usize,
    product: &ProductCommand,
    request: &Path,
    item_count: Option<usize>,
    timeout: Duration,
) -> io::Result<ProductObservation> {
    let arguments = [
        OsStr::new("analyze"),
        request.as_os_str(),
        OsStr::new("--format"),
        OsStr::new("json"),
        OsStr::new("--observe-routes"),
    ];
    let product_version = product_version(&product.executable);
    let executable_sha256 = executable_sha256(&product.executable).ok();
    let ProductCapture {
        load_before,
        load_after,
        wall_ns,
        sampled_peak_rss_lower_bound_bytes,
        linux_os_reported_peak_rss_bytes,
        exit_code,
        timed_out,
        stdout_bytes,
        stderr_bytes,
    } = capture_product(&product.executable, &arguments, timeout)?;
    let stdout = String::from_utf8_lossy(&stdout_bytes).into_owned();
    let stderr = String::from_utf8_lossy(&stderr_bytes).into_owned();
    let expected_exit = exit_code == Some(product.expected_exit_code);

    let mut refusal = if timed_out {
        Some("product request timed out".to_owned())
    } else if !expected_exit {
        Some(format!(
            "expected exit {}, observed {:?}",
            product.expected_exit_code, exit_code
        ))
    } else {
        None
    };
    let parsed_stdout = parse_product_outcome(&stdout_bytes);
    let parsed_stderr = parse_product_outcome(&stderr_bytes);
    let outcome_from_stderr = parsed_stdout.is_none() && parsed_stderr.is_some();
    let parsed = parsed_stdout.or(parsed_stderr);
    let outcome_present = parsed.as_ref().is_some_and(|value| {
        value["format"] == "filament-outcome/1" && value["operation"] == "analyze"
    });
    let observed_backends = parsed.as_ref().map(item_backends).unwrap_or_default();
    let route_evidence = parsed
        .as_ref()
        .map(|value| {
            product_route_evidence(
                value,
                &stderr,
                &product.expected_backend,
                product.expected_execution_class,
            )
        })
        .unwrap_or_else(|| {
            vec![not_run_route_evidence(
                &product.expected_backend,
                product.expected_execution_class,
                if timed_out {
                    "product_request_timeout"
                } else {
                    "product_outcome_missing"
                },
                if timed_out {
                    "timeout"
                } else {
                    "missing-public-outcome"
                },
            )]
        });
    let route_qualified = !outcome_from_stderr
        && parsed.as_ref().is_some_and(|value| {
            has_qualified_product_route(
                value,
                &observed_backends,
                &route_evidence,
                &product.expected_backend,
                product.expected_execution_class,
            )
        });
    let item_coverage = parsed.as_ref().is_some_and(|value| {
        item_count.is_none_or(|expected| has_requested_item_coverage(value, expected))
    });
    let complete_result = !outcome_from_stderr
        && item_coverage
        && parsed.as_ref().is_some_and(has_complete_analysis_result);
    let settled_result = parsed.as_ref().is_some_and(has_terminal_analysis_result);
    if !settled_result && !timed_out {
        if let Some(reason) = parsed.as_ref().and_then(outcome_refusal_reason) {
            refusal = Some(reason);
        } else if let Some(reason) = parsed.as_ref().and_then(outcome_result_cause) {
            refusal = Some(reason);
        } else if let Some(reason) = route_decline_reason(&route_evidence) {
            refusal = Some(reason);
        } else if refusal.is_none() {
            refusal =
                Some("product outcome contains an incomplete or unsupported result".to_owned());
        }
    }
    if !outcome_present && refusal.is_none() {
        refusal = Some("stdout lacks a complete filament-outcome/1 analysis document".to_owned());
    }
    if outcome_present && !item_coverage && refusal.is_none() {
        refusal = Some("public outcome does not cover all frozen request items".to_owned());
    }
    if !route_qualified && refusal.is_none() {
        refusal = route_decline_reason(&route_evidence).or_else(|| {
            Some(format!(
                "expected executed backend {}; observed {:?}",
                product.expected_backend, observed_backends
            ))
        });
    }
    let semantic_outcome = parsed
        .as_ref()
        .filter(|_| outcome_present)
        .map(project_outcome);

    Ok(ProductObservation {
        side: side.to_owned(),
        row_id: None,
        round,
        executable: product.executable.clone(),
        product_version,
        executable_sha256,
        host_os: std::env::consts::OS.to_owned(),
        host_cpu: host_cpu(),
        load_before,
        load_after,
        wall_ns,
        sampled_peak_rss_lower_bound_bytes,
        linux_os_reported_peak_rss_bytes,
        exit_code,
        expected_exit_code: product.expected_exit_code,
        observed_backends,
        route_evidence,
        route_qualified,
        outcome_present,
        outcome_from_stderr,
        complete_result,
        settled_result,
        expected_exit,
        stdout,
        stderr,
        refusal,
        semantic_outcome,
    })
}

fn wait_product_child(
    child: &mut std::process::Child,
    child_id: u32,
    deadline: Instant,
) -> io::Result<(ExitStatus, bool)> {
    #[cfg(target_os = "linux")]
    {
        use nix::sys::signal::{kill, killpg, Signal};
        use nix::unistd::Pid;

        let mut timed_out = false;
        loop {
            if let Some(status) = child.try_wait()? {
                return Ok((status, timed_out));
            }
            if Instant::now() >= deadline {
                let wrapper_pid = i32::try_from(child_id)
                    .map_err(|_| io::Error::other("wrapper PID does not fit Linux pid_t"))?;
                if let Some(product_id) = product_process_id(child_id) {
                    let product_pid = i32::try_from(product_id)
                        .map_err(|_| io::Error::other("product PID does not fit Linux pid_t"))?;
                    if let Err(error) = kill(Pid::from_raw(product_pid), Signal::SIGKILL) {
                        if error != nix::errno::Errno::ESRCH {
                            let _ = killpg(Pid::from_raw(wrapper_pid), Signal::SIGKILL);
                        }
                    }
                } else {
                    // If GNU time has not forked the command yet, or procfs cannot
                    // identify it, terminate the dedicated process group so a
                    // timeout cannot fall through to an unbounded wait.
                    let _ = killpg(Pid::from_raw(wrapper_pid), Signal::SIGKILL);
                }
                timed_out = true;
                return Ok((child.wait()?, timed_out));
            }
            std::thread::park_timeout(Duration::from_millis(1));
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = child_id;
        let mut timed_out = false;
        loop {
            if let Some(status) = child.try_wait()? {
                return Ok((status, timed_out));
            }
            if Instant::now() >= deadline {
                timed_out = true;
                let _ = child.kill();
                return Ok((child.wait()?, timed_out));
            }
            std::thread::yield_now();
        }
    }
}

#[cfg(target_os = "linux")]
fn product_process_id(wrapper_id: u32) -> Option<u32> {
    let child_list =
        fs::read_to_string(format!("/proc/{wrapper_id}/task/{wrapper_id}/children")).ok()?;
    child_list.split_whitespace().next()?.parse().ok()
}

#[cfg(not(target_os = "linux"))]
fn product_process_id(child_id: u32) -> Option<u32> {
    Some(child_id)
}

#[cfg(target_os = "linux")]
fn parse_linux_time_peak_rss(text: &str) -> Option<u64> {
    text.trim().parse::<u64>().ok()?.checked_mul(1024)
}

fn product_version(executable: &Path) -> Option<String> {
    let output = Command::new(executable).arg("--version").output().ok()?;
    if !output.status.success() {
        return None;
    }
    let version = String::from_utf8(output.stdout).ok()?;
    let version = version.trim();
    (!version.is_empty()).then(|| version.to_owned())
}

fn executable_sha256(executable: &Path) -> io::Result<String> {
    let mut file = File::open(executable)?;
    let mut digest = sha2::Sha256::new();
    let mut buffer = [0_u8; 64 * 1024];
    loop {
        let read = file.read(&mut buffer)?;
        if read == 0 {
            break;
        }
        digest.update(&buffer[..read]);
    }
    Ok(format!("{:x}", digest.finalize()))
}

fn load_average() -> Option<String> {
    #[cfg(target_os = "linux")]
    {
        return fs::read_to_string("/proc/loadavg")
            .ok()?
            .split_whitespace()
            .next()
            .map(str::to_owned);
    }
    #[cfg(not(target_os = "linux"))]
    {
        None
    }
}

fn host_cpu() -> Option<String> {
    #[cfg(target_os = "linux")]
    {
        return fs::read_to_string("/proc/cpuinfo")
            .ok()?
            .lines()
            .find_map(|line| {
                let (key, value) = line.split_once(':')?;
                matches!(key.trim(), "model name" | "Hardware").then(|| value.trim().to_owned())
            });
    }
    #[cfg(not(target_os = "linux"))]
    {
        None
    }
}

fn item_backends(outcome: &Value) -> Vec<String> {
    outcome["items"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|item| item["record"]["backend"].as_str().map(str::to_owned))
        .collect()
}

fn requested_item_count(bytes: &[u8]) -> io::Result<usize> {
    let value: Value = serde_json::from_slice(bytes)?;
    let items = value["request"]["items"].as_array();
    match items {
        Some(items)
            if value["format"] == "native-analyze/1"
                && !items.is_empty()
                && items.iter().all(Value::is_object) =>
        {
            Ok(items.len())
        }
        _ => Err(io::Error::other(
            "paired qualification requires a native-analyze/1 request with explicit items",
        )),
    }
}

fn has_requested_item_coverage(outcome: &Value, expected: usize) -> bool {
    outcome["items"].as_array().is_some_and(|items| {
        items.len() == expected
            && items
                .iter()
                .enumerate()
                .all(|(index, item)| item["request_index"].as_u64() == u64::try_from(index).ok())
    })
}

fn parse_product_outcome(bytes: &[u8]) -> Option<Value> {
    // Preserve the exact public document, including release-specific evidence
    // fields. The report is an observer and must not erase route details merely
    // because its workspace's typed reader predates the installed Driver.
    let value: Value = serde_json::from_slice(bytes).ok()?;
    if valid_core_outcome(&value) {
        return Some(value);
    }
    fsl_replay::read_outcome_document(bytes)
        .ok()
        .and_then(|document| serde_json::to_value(document).ok())
        .filter(valid_core_outcome)
}

fn valid_core_outcome(outcome: &Value) -> bool {
    if outcome["format"] != "filament-outcome/1"
        || outcome["operation"] != "analyze"
        || !matches!(
            outcome["category"].as_str(),
            Some(
                "success"
                    | "violation"
                    | "refusal"
                    | "incomplete"
                    | "unsupported"
                    | "internal-failure"
            )
        )
        || !matches!(
            outcome["aggregate"]["status"].as_str(),
            Some("complete" | "incomplete")
        )
        || !outcome["aggregate"]["gaps"].is_array()
    {
        return false;
    }
    let Some(items) = outcome["items"].as_array() else {
        return false;
    };
    let diagnostics_valid = outcome["diagnostics"].as_array().is_none_or(|rows| {
        rows.iter().all(|row| {
            row["code"].as_str().is_some_and(|value| !value.is_empty())
                && row["cause"].as_str().is_some_and(|value| !value.is_empty())
                && row["message"].as_str().is_some()
        })
    });
    if !diagnostics_valid {
        return false;
    }
    if items.is_empty() {
        return matches!(
            outcome["category"].as_str(),
            Some("refusal" | "incomplete" | "unsupported" | "internal-failure")
        ) && outcome["diagnostics"]
            .as_array()
            .is_some_and(|rows| !rows.is_empty());
    }
    items.iter().enumerate().all(|(index, item)| {
        let Some(record) = item["record"].as_object() else {
            return false;
        };
        item["request_index"].as_u64() == u64::try_from(index).ok()
            && optional_certificate_identity_is_valid(item)
            && match record.get("settled_by").and_then(Value::as_str) {
                Some("result") => {
                    let backend = record
                        .get("backend")
                        .and_then(Value::as_str)
                        .is_some_and(|backend| !backend.is_empty());
                    let category = matches!(
                        item["category"].as_str(),
                        Some("success" | "violation" | "incomplete")
                    );
                    let result = record.get("result").and_then(Value::as_str);
                    backend
                        && category
                        && result.is_some_and(|result| !result.is_empty())
                        && match result {
                            Some("proved") => valid_proof_summary(item),
                            Some("refuted") => valid_concrete_counterexample(item),
                            _ => true,
                        }
                }
                Some("diagnostic" | "disposition") => {
                    record.get("diagnostic").is_some_and(|diagnostic| {
                        diagnostic["code"]
                            .as_str()
                            .is_some_and(|value| !value.is_empty())
                            && diagnostic["cause"]
                                .as_str()
                                .is_some_and(|value| !value.is_empty())
                            && diagnostic["message"].as_str().is_some()
                    })
                }
                _ => false,
            }
    })
}

fn optional_certificate_identity_is_valid(item: &Value) -> bool {
    let Some(certificate) = item.get("certificate") else {
        return true;
    };
    let Some(certificate) = certificate.as_object() else {
        return false;
    };
    let Some(identity) = certificate.get("identity") else {
        return false;
    };
    let Some(identity) = identity.as_object() else {
        return false;
    };
    let Some(node_id) = identity.get("node_id") else {
        return false;
    };
    identity
        .get("model")
        .and_then(Value::as_str)
        .is_some_and(|model| !model.is_empty())
        && identity
            .get("ordinal")
            .and_then(Value::as_u64)
            .is_some_and(|ordinal| u32::try_from(ordinal).is_ok())
        && serde_json::from_value::<filament_contract_model::CertificateNodeId>(node_id.clone())
            .is_ok()
}

fn valid_proof_summary(item: &Value) -> bool {
    item["record"]["basis"]["type"]
        .as_str()
        .is_some_and(|basis| !basis.is_empty())
        && matches!(
            item["record"]["certification"].as_str(),
            Some("certified" | "uncertified" | "trusted")
        )
}

fn valid_concrete_counterexample(item: &Value) -> bool {
    let counterexample = &item["counterexample"];
    let kind = counterexample["kind"].as_str();
    counterexample.is_object()
        && kind.is_some_and(|kind| !kind.is_empty())
        && counterexample["trace"]
            .as_str()
            .is_some_and(|trace| !trace.is_empty())
        && counterexample["prefix"]
            .as_array()
            .is_some_and(|prefix| prefix.iter().all(Value::is_object))
        && counterexample["loop"].is_array()
        && match kind {
            Some("deadlock" | "time-lock") => counterexample
                .get("trace_position")
                .is_some_and(Value::is_null),
            Some(_) => counterexample
                .get("trace_position")
                .and_then(Value::as_u64)
                .is_some(),
            None => false,
        }
        && counterexample
            .get("initial_state")
            .and_then(Value::as_u64)
            .is_some()
}

fn product_route_evidence(
    outcome: &Value,
    stderr: &str,
    expected_backend: &str,
    expected_execution_class: Option<ProductExecutionClass>,
) -> Vec<ProductRouteEvidence> {
    let item_count = outcome["items"].as_array().map_or(0, Vec::len);
    let routes = route_receipt::read_terminal_routes(stderr, item_count);
    let mut evidence: Vec<_> = outcome["items"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|item| {
            let backend = item["record"]["backend"].as_str().map(str::to_owned);
            let request_index = item["request_index"].as_u64();
            let observation = request_index
                .and_then(|index| routes.as_ref()?.get(&index));
            let exploration_method = item["accounting"]["method"].as_str().map(str::to_owned);
            let mut typed_decline = route_decline(item);
            let execution_class = observation
                .and_then(route_receipt::DriverObservation::execution_class)
                .unwrap_or_else(|| {
                    if backend.is_none() && typed_decline.is_some() {
                        ProductExecutionClass::NotRun
                    } else {
                        ProductExecutionClass::NotExposed
                    }
                });
            let ordered_discovery = observation
                .and_then(|route| route.ordered_discovery.as_ref())
                .map(|probe| ProductOrderedDiscoveryEvidence {
                    completed: probe.completed,
                    scalar_specialized: probe.scalar_specialized,
                    direct: probe.direct,
                    staged: probe.staged,
                    delivery: match (probe.direct, probe.staged) {
                        (Some(true), Some(true)) => Some(ProductOrderedDelivery::Mixed),
                        (Some(true), Some(false)) => Some(ProductOrderedDelivery::Direct),
                        (Some(false), Some(true)) => Some(ProductOrderedDelivery::Staged),
                        _ => None,
                    },
                    row_stride_bytes: probe.row_stride_bytes,
                    row_bits: probe.row_bits,
                    product: probe.product.clone(),
                    storage: probe.storage.clone(),
                    workers: probe.workers,
                    states: probe.states,
                    positions: probe.positions,
                    transitions: probe.transitions,
                });
            if observation.is_some_and(|observed| observed.backend != backend) {
                typed_decline.get_or_insert_with(|| ProductRouteDecline {
                    code: Some("route_outcome_mismatch".to_owned()),
                    cause: Some("settled-backend-mismatch".to_owned()),
                    message: Some("Driver route receipt and public result name different backends".to_owned()),
                });
            }
            if backend.as_deref().is_some_and(|actual| actual != expected_backend) {
                typed_decline.get_or_insert_with(|| ProductRouteDecline {
                    code: Some("requested_route_mismatch".to_owned()),
                    cause: Some("fallback-executed".to_owned()),
                    message: Some(format!(
                        "requested backend {expected_backend}, but product executed {backend:?}"
                    )),
                });
            }
            if let Some(expected) = expected_execution_class {
                if execution_class != expected
                    && !matches!(execution_class, ProductExecutionClass::NotExposed | ProductExecutionClass::NotRun)
                {
                    typed_decline.get_or_insert_with(|| ProductRouteDecline {
                        code: Some("requested_route_mismatch".to_owned()),
                        cause: Some("execution-class-mismatch".to_owned()),
                        message: Some(format!(
                            "requested execution class {expected:?}, but product reported {execution_class:?}"
                        )),
                    });
                }
            }
            ProductRouteEvidence {
                request_index,
                requested_backend: expected_backend.to_owned(),
                requested_execution_class: expected_execution_class,
                claim_name: item["claim_name"].as_str().map(str::to_owned),
                backend,
                exploration_method,
                result_cause: item["record"].get("cause").cloned(),
                execution_class,
                ordered_discovery,
                predicate_method: item["route"]["predicate_method"]
                    .as_str()
                    .or_else(|| item["execution"]["predicate_method"].as_str())
                    .map(str::to_owned),
                discovered_states: value_u64(&item["exploration"]["states"]),
                transitions: value_u64(&item["exploration"]["transitions"]),
                typed_decline,
            }
        })
        .collect();
    if evidence.is_empty() {
        let diagnostic = outcome["diagnostics"]
            .as_array()
            .and_then(|rows| rows.first());
        evidence.push(ProductRouteEvidence {
            request_index: None,
            requested_backend: expected_backend.to_owned(),
            requested_execution_class: expected_execution_class,
            claim_name: None,
            backend: None,
            exploration_method: None,
            result_cause: None,
            execution_class: ProductExecutionClass::NotRun,
            ordered_discovery: None,
            predicate_method: None,
            discovered_states: None,
            transitions: None,
            typed_decline: Some(diagnostic.map_or_else(
                || ProductRouteDecline {
                    code: Some("route_not_run".to_owned()),
                    cause: Some("no-item-result".to_owned()),
                    message: Some("public outcome contains no requested route result".to_owned()),
                },
                route_decline_from_diagnostic,
            )),
        });
    }
    for row in &mut evidence {
        if row.execution_class == ProductExecutionClass::NotExposed && row.typed_decline.is_none() {
            row.typed_decline = Some(ProductRouteDecline {
                code: Some("route_not_exposed".to_owned()),
                cause: Some("execution-class-unavailable".to_owned()),
                message: Some(format!(
                    "public outcome did not expose whether backend {:?} used general, compiled, or mixed execution",
                    row.backend
                )),
            });
        }
    }
    evidence
}

fn not_run_route_evidence(
    expected_backend: &str,
    expected_execution_class: Option<ProductExecutionClass>,
    code: &str,
    cause: &str,
) -> ProductRouteEvidence {
    ProductRouteEvidence {
        request_index: None,
        requested_backend: expected_backend.to_owned(),
        requested_execution_class: expected_execution_class,
        claim_name: None,
        backend: None,
        exploration_method: None,
        result_cause: None,
        execution_class: ProductExecutionClass::NotRun,
        ordered_discovery: None,
        predicate_method: None,
        discovered_states: None,
        transitions: None,
        typed_decline: Some(ProductRouteDecline {
            code: Some(code.to_owned()),
            cause: Some(cause.to_owned()),
            message: None,
        }),
    }
}

fn route_decline(item: &Value) -> Option<ProductRouteDecline> {
    let diagnostic = &item["record"]["diagnostic"];
    diagnostic
        .is_object()
        .then(|| route_decline_from_diagnostic(diagnostic))
}

fn route_decline_from_diagnostic(diagnostic: &Value) -> ProductRouteDecline {
    ProductRouteDecline {
        code: diagnostic["code"].as_str().map(str::to_owned),
        cause: diagnostic["cause"].as_str().map(str::to_owned),
        message: diagnostic["message"].as_str().map(str::to_owned),
    }
}

fn value_u64(value: &Value) -> Option<u64> {
    value
        .as_u64()
        .or_else(|| value.as_str().and_then(|text| text.parse().ok()))
}

fn has_complete_route_evidence(outcome: &Value, backend_count: usize) -> bool {
    outcome["items"]
        .as_array()
        .is_some_and(|items| !items.is_empty() && items.len() == backend_count)
}

fn has_qualified_product_route(
    outcome: &Value,
    observed_backends: &[String],
    evidence: &[ProductRouteEvidence],
    expected_backend: &str,
    expected_class: Option<ProductExecutionClass>,
) -> bool {
    has_complete_route_evidence(outcome, observed_backends.len())
        && evidence.len() == observed_backends.len()
        && evidence
            .iter()
            .enumerate()
            .all(|(index, item)| item.request_index == u64::try_from(index).ok())
        && route_evidence_is_qualified_for_class(evidence, expected_backend, expected_class)
        && observed_backends
            .iter()
            .all(|backend| backend == expected_backend)
}

#[cfg(test)]
fn route_evidence_is_qualified(evidence: &[ProductRouteEvidence], expected_backend: &str) -> bool {
    route_evidence_is_qualified_for_class(evidence, expected_backend, None)
}

fn route_evidence_is_qualified_for_class(
    evidence: &[ProductRouteEvidence],
    expected_backend: &str,
    expected_execution_class: Option<ProductExecutionClass>,
) -> bool {
    !evidence.is_empty()
        && evidence.iter().all(|row| {
            matches!(
                row.execution_class,
                ProductExecutionClass::General
                    | ProductExecutionClass::Compiled
                    | ProductExecutionClass::Mixed
            ) && row.backend.as_deref() == Some(expected_backend)
                && expected_execution_class.is_none_or(|expected| row.execution_class == expected)
                && row.typed_decline.is_none()
        })
}

fn has_complete_analysis_result(outcome: &Value) -> bool {
    let Some(items) = outcome["items"].as_array() else {
        return false;
    };
    if items.is_empty() || !valid_core_outcome(outcome) {
        return false;
    }
    outcome["category"] == "success"
        && outcome["aggregate"]["status"] == "complete"
        && outcome["aggregate"]["gaps"]
            .as_array()
            .is_some_and(Vec::is_empty)
        && items.iter().all(|item| {
            item["category"] == "success"
                && item["record"]["settled_by"] == "result"
                && item["record"]["result"] == "proved"
        })
}

fn has_terminal_analysis_result(outcome: &Value) -> bool {
    if has_complete_analysis_result(outcome) {
        return true;
    }
    let Some(items) = outcome["items"].as_array() else {
        return false;
    };
    valid_core_outcome(outcome)
        && outcome["category"] == "violation"
        && outcome["aggregate"]["status"] == "incomplete"
        && outcome["aggregate"]["gaps"].as_array().is_some_and(|gaps| {
            !gaps.is_empty() && gaps.iter().all(|gap| gap["reason"] == "not-proved")
        })
        && items.iter().all(|item| {
            item["category"] == "violation"
                && item["record"]["settled_by"] == "result"
                && item["record"]["result"] == "refuted"
        })
}

fn outcome_refusal_reason(outcome: &Value) -> Option<String> {
    let diagnostic = outcome["diagnostics"].as_array()?.first()?;
    let code = diagnostic["code"].as_str()?;
    let message = diagnostic["message"].as_str()?;
    Some(format!("product refusal {code}: {message}"))
}

fn outcome_result_cause(outcome: &Value) -> Option<String> {
    outcome["items"]
        .as_array()?
        .iter()
        .find_map(|item| {
            let cause = item["record"].get("cause")?;
            (!cause.is_null() && cause != "").then(|| {
                cause
                    .as_str()
                    .map(str::to_owned)
                    .unwrap_or_else(|| cause.to_string())
            })
        })
        .map(|cause| format!("product item stopped: {cause}"))
}

fn route_decline_reason(evidence: &[ProductRouteEvidence]) -> Option<String> {
    let decline = evidence.iter().find_map(|row| row.typed_decline.as_ref())?;
    Some(format!(
        "route refusal {}{}{}",
        decline.code.as_deref().unwrap_or("unknown"),
        decline
            .cause
            .as_deref()
            .map(|cause| format!("/{cause}"))
            .unwrap_or_default(),
        decline
            .message
            .as_deref()
            .map(|message| format!(": {message}"))
            .unwrap_or_default()
    ))
}

fn project_outcome(outcome: &Value) -> Value {
    let mut projected = outcome.clone();
    projected
        .as_object_mut()
        .map(|object| object.remove("registry"));
    if let Some(items) = projected["items"].as_array_mut() {
        for item in items {
            if let Some(object) = item.as_object_mut() {
                object.remove("accounting");
                object.remove("route");
            }
            if let Some(execution) = item.get_mut("execution").and_then(Value::as_object_mut) {
                execution.remove("class");
                execution.remove("predicate_method");
                if execution.is_empty() {
                    item.as_object_mut()
                        .map(|object| object.remove("execution"));
                }
            }
            if let Some(record) = item["record"].as_object_mut() {
                record.remove("backend");
                record.remove("settled_by");
                record.remove("execution_class");
            }
        }
    }
    projected
}

fn process_memory(pid: u32) -> Option<(u64, u64)> {
    #[cfg(target_os = "linux")]
    {
        let status = fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
        let (rss_kib, hwm_kib) = parse_linux_process_memory(&status)?;
        return Some((rss_kib.checked_mul(1024)?, hwm_kib.checked_mul(1024)?));
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = pid;
        None
    }
}

fn parse_linux_process_memory(status: &str) -> Option<(u64, u64)> {
    let value = |key: &str| {
        status.lines().find_map(|line| {
            line.strip_prefix(key)?
                .split_whitespace()
                .next()?
                .parse::<u64>()
                .ok()
        })
    };
    Some((value("VmRSS:")?, value("VmHWM:")?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn general_receipt(backend: &str) -> String {
        json!({
            "format": "fsl-analyze-route-observation/1",
            "observations": [{
                "request_index": 0,
                "backend": backend,
                "stage": "native_returned",
                "refused": false,
                "execution_class": "general"
            }]
        })
        .to_string()
    }

    #[test]
    fn semantic_projection_preserves_results_and_order_but_ignores_route_metadata() {
        let left = json!({
            "format":"filament-outcome/1", "operation":"analyze", "registry":[{"backend":"en-1"}],
            "items":[{"request_index":0,"record":{"backend":"en-1","settled_by":"result","verdict":"holds"},"result":"same"}]
        });
        let right = json!({
            "format":"filament-outcome/1", "operation":"analyze", "registry":[{"backend":"native"}],
            "items":[{"request_index":0,"record":{"backend":"native","settled_by":"result","verdict":"holds"},"result":"same"}]
        });
        assert_eq!(project_outcome(&left), project_outcome(&right));

        let reordered = json!({
            "format":"filament-outcome/1", "operation":"analyze", "registry":[],
            "items":[{"request_index":1,"record":{"backend":"native","verdict":"holds"},"result":"same"}]
        });
        assert_ne!(project_outcome(&left), project_outcome(&reordered));
    }

    #[test]
    fn backend_readback_rejects_missing_and_fallback_records() {
        let missing = json!({"items":[{"request_index":0,"record":{"verdict":"holds"}}]});
        let fallback = json!({"items":[{"request_index":0,"record":{"backend":"en-1"}}]});
        assert!(item_backends(&missing).is_empty());
        assert_eq!(item_backends(&fallback), ["en-1"]);
        assert!(!has_complete_route_evidence(
            &missing,
            item_backends(&missing).len()
        ));
        assert!(has_complete_route_evidence(
            &fallback,
            item_backends(&fallback).len()
        ));
    }

    #[test]
    fn public_route_evidence_reports_general_exploration_and_search_counts() {
        let outcome = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "aggregate":{"status":"complete","gaps":[]},
            "items":[{
                "request_index":0,
                "claim_name":"HanoiInvariant",
                "route":{"execution_class":"general","predicate_method":"en-1-closure"},
                "accounting":{"method":"exploration"},
                "exploration":{"states":"27","transitions":"78"},
                "record":{"backend":"en-1","basis":{"type":"exhaustive"},"result":"proved"}
            }]
        });
        let receipt = general_receipt("en-1");
        let evidence = product_route_evidence(&outcome, &receipt, "en-1", None);
        assert_eq!(evidence.len(), 1);
        let row = &evidence[0];
        assert_eq!(row.requested_backend, "en-1");
        assert_eq!(row.backend.as_deref(), Some("en-1"));
        assert_eq!(row.exploration_method.as_deref(), Some("exploration"));
        assert_eq!(row.execution_class, ProductExecutionClass::General);
        assert_eq!(row.predicate_method.as_deref(), Some("en-1-closure"));
        assert_eq!(row.discovered_states, Some(27));
        assert_eq!(row.transitions, Some(78));
        assert!(row.typed_decline.is_none());
        assert!(route_evidence_is_qualified(&evidence, "en-1"));
        assert!(route_evidence_is_qualified_for_class(
            &evidence,
            "en-1",
            Some(ProductExecutionClass::General)
        ));
        assert!(!route_evidence_is_qualified_for_class(
            &evidence,
            "en-1",
            Some(ProductExecutionClass::Compiled)
        ));
        let compiled_required = product_route_evidence(
            &outcome,
            &receipt,
            "en-1",
            Some(ProductExecutionClass::Compiled),
        );
        assert_eq!(
            compiled_required[0].requested_execution_class,
            Some(ProductExecutionClass::Compiled)
        );
        assert_eq!(
            compiled_required[0]
                .typed_decline
                .as_ref()
                .unwrap()
                .code
                .as_deref(),
            Some("requested_route_mismatch")
        );
        assert!(!route_evidence_is_qualified_for_class(
            &compiled_required,
            "en-1",
            Some(ProductExecutionClass::Compiled)
        ));
        let serialized = serde_json::to_value(row).unwrap();
        assert_eq!(serialized["execution_class"], "general");
        assert_eq!(serialized["discovered_states"], 27);
        assert_eq!(serialized["transitions"], 78);
    }

    #[test]
    fn a_refuted_en1_claim_still_reports_its_exploration_route() {
        let violation = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"violation",
            "aggregate":{"status":"incomplete","gaps":[{"reason":"not-proved"}]},
            "items":[{
                "request_index":0,
                "claim_name":"NotSolved",
                "route":{"execution_class":"general","predicate_method":"en-1-closure"},
                "accounting":{"method":"exploration"},
                "exploration":{"states":"13","transitions":"65"},
                "record":{"backend":"en-1","settled_by":"result","result":"refuted"},
                "counterexample":{"kind":"formula","trace":"observed","prefix":[{"state":0}],"loop":[],"initial_state":0,"trace_position":0},
                "replay":{"reproduced":true}
            }]
        });
        let evidence = product_route_evidence(&violation, &general_receipt("en-1"), "en-1", None);
        assert_eq!(evidence.len(), 1);
        let row = &evidence[0];
        assert_eq!(row.backend.as_deref(), Some("en-1"));
        assert_eq!(row.execution_class, ProductExecutionClass::General);
        assert_eq!(row.exploration_method.as_deref(), Some("exploration"));
        assert_eq!(row.predicate_method.as_deref(), Some("en-1-closure"));
        assert_eq!(row.discovered_states, Some(13));
        assert_eq!(row.transitions, Some(65));
        assert!(row.typed_decline.is_none());
        assert!(route_evidence_is_qualified(&evidence, "en-1"));
    }

    #[test]
    fn exploration_counts_and_certificate_names_do_not_infer_execution_route() {
        let outcome = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "aggregate":{"status":"complete","gaps":[]},
            "items":[{
                "request_index":0,"claim_name":"Bounded",
                "accounting":{"method":"exploration"},
                "certificate":{"checker":"en-1-closure"},
                "exploration":{"states":27,"transitions":78},
                "record":{"backend":"en-1","settled_by":"result","result":"proved"}
            }]
        });
        let evidence = product_route_evidence(&outcome, "", "en-1", None);
        assert_eq!(
            evidence[0].execution_class,
            ProductExecutionClass::NotExposed
        );
        assert_eq!(evidence[0].predicate_method, None);
        assert_eq!(evidence[0].discovered_states, Some(27));
        assert_eq!(evidence[0].transitions, Some(78));
        assert_eq!(
            evidence[0].typed_decline.as_ref().unwrap().code.as_deref(),
            Some("route_not_exposed")
        );
        assert!(!route_evidence_is_qualified(&evidence, "en-1"));
    }

    #[test]
    fn route_evidence_preserves_typed_declines_and_unexposed_classes() {
        let refusal = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "aggregate":{"status":"incomplete","gaps":[]}, "items":[],
            "diagnostics":[{"code":"invalid_model_binding","cause":"malformed-declaration","message":"missing domain identity"}]
        });
        let evidence = product_route_evidence(&refusal, "", "en-1", None);
        assert_eq!(evidence[0].execution_class, ProductExecutionClass::NotRun);
        let decline = evidence[0].typed_decline.as_ref().unwrap();
        assert_eq!(decline.code.as_deref(), Some("invalid_model_binding"));
        assert_eq!(decline.cause.as_deref(), Some("malformed-declaration"));
        assert!(!route_evidence_is_qualified(&evidence, "en-1"));

        let unknown = json!({"items":[{"record":{"backend":"native"}}]});
        let evidence = product_route_evidence(&unknown, "", "native", None);
        assert_eq!(
            evidence[0].execution_class,
            ProductExecutionClass::NotExposed
        );
        assert_eq!(
            evidence[0].typed_decline.as_ref().unwrap().code.as_deref(),
            Some("route_not_exposed")
        );
        assert!(!route_evidence_is_qualified(&evidence, "native"));

        let item_refusal = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"incomplete",
            "aggregate":{"status":"incomplete","gaps":[{"reason":"native-route-refused"}]},
            "diagnostics":[],
            "items":[{
                "request_index":0,
                "category":"incomplete",
                "record":{"settled_by":"disposition","diagnostic":{
                    "code":"native_route_refused","cause":"unsupported-shape","message":"no compiled route"
                }}
            }]
        });
        assert!(valid_core_outcome(&item_refusal));
        let evidence = product_route_evidence(&item_refusal, "", "native", None);
        assert_eq!(evidence[0].execution_class, ProductExecutionClass::NotRun);
        assert_eq!(
            evidence[0].typed_decline.as_ref().unwrap().code.as_deref(),
            Some("native_route_refused")
        );

        let fallback = json!({
            "items":[{
                "request_index":0,"claim_name":"Bounded",
                "route":{"execution_class":"general"},
                "record":{"backend":"en-1","settled_by":"result","result":"proved"}
            }]
        });
        let evidence = product_route_evidence(&fallback, &general_receipt("en-1"), "native", None);
        assert_eq!(evidence[0].execution_class, ProductExecutionClass::General);
        assert_eq!(evidence[0].backend.as_deref(), Some("en-1"));
        assert_eq!(
            evidence[0].typed_decline.as_ref().unwrap().code.as_deref(),
            Some("requested_route_mismatch")
        );
        assert!(!route_evidence_is_qualified(&evidence, "native"));
    }

    #[test]
    fn a_missing_product_outcome_records_a_typed_not_run_route() {
        let timeout = not_run_route_evidence("en-1", None, "product_request_timeout", "timeout");
        assert_eq!(timeout.execution_class, ProductExecutionClass::NotRun);
        assert_eq!(timeout.requested_backend, "en-1");
        let decline = timeout.typed_decline.as_ref().unwrap();
        assert_eq!(decline.code.as_deref(), Some("product_request_timeout"));
        assert_eq!(decline.cause.as_deref(), Some("timeout"));
        assert!(!route_evidence_is_qualified(&[timeout], "en-1"));

        let missing = not_run_route_evidence(
            "en-1",
            None,
            "product_outcome_missing",
            "missing-public-outcome",
        );
        let decline = missing.typed_decline.as_ref().unwrap();
        assert_eq!(decline.code.as_deref(), Some("product_outcome_missing"));
        assert_eq!(decline.cause.as_deref(), Some("missing-public-outcome"));
        assert!(!route_evidence_is_qualified(&[missing], "en-1"));
    }

    #[test]
    fn linux_process_status_keeps_current_rss_and_os_hwm_distinct() {
        let (sampled_rss_kib, os_hwm_kib) = parse_linux_process_memory(
            "Name: fsl\nVmPeak: 51200 kB\nVmHWM: 42000 kB\nVmRSS: 12800 kB\n",
        )
        .unwrap();
        assert_eq!(sampled_rss_kib, 12_800);
        assert_eq!(os_hwm_kib, 42_000);
        assert!(os_hwm_kib >= sampled_rss_kib);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn gnu_time_process_accounting_parses_child_peak_rss() {
        assert_eq!(parse_linux_time_peak_rss("42000\n"), Some(42_000 * 1024));
        assert_eq!(parse_linux_time_peak_rss("not-a-number\n"), None);

        let output_dir = tempfile::tempdir().unwrap();
        let usage = output_dir.path().join("usage");
        let status = Command::new("/usr/bin/time")
            .args(["-q", "-o"])
            .arg(&usage)
            .args(["-f", "%M", "--", "/bin/false"])
            .status()
            .unwrap();
        assert!(!status.success());
        let text = fs::read_to_string(usage).unwrap();
        assert!(parse_linux_time_peak_rss(&text).is_some(), "{text:?}");
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn linux_timeout_terminates_the_product_process_group() {
        use std::os::unix::process::CommandExt;

        let mut command = Command::new("/usr/bin/time");
        command
            .args(["-q", "-f", "%M", "--", "/bin/sleep", "30"])
            .process_group(0);
        let mut child = command.spawn().unwrap();
        let child_id = child.id();
        let (status, timed_out) = wait_product_child(&mut child, child_id, Instant::now()).unwrap();
        assert!(timed_out);
        assert!(!status.success());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn child_observation_reports_linux_os_peak_separately_from_sampled_rss() {
        let directory = tempfile::tempdir().unwrap();
        let request = directory.path().join("request.json");
        std::fs::write(&request, b"{}").unwrap();
        let product = ProductCommand {
            executable: std::env::current_exe().unwrap(),
            expected_backend: "en-1".to_owned(),
            expected_execution_class: None,
            expected_exit_code: 2,
        };
        let observation =
            observe_product_request("rss-control", &product, &request, Duration::from_secs(5))
                .expect("test child can be observed");
        assert_eq!(observation.side, "observation");
        assert_eq!(observation.row_id.as_deref(), Some("rss-control"));
        let reported = observation.linux_os_reported_peak_rss_bytes.unwrap();
        assert!(reported > 0);
        if let Some(sampled) = observation.sampled_peak_rss_lower_bound_bytes {
            assert!(
                reported >= sampled,
                "OS high-water must cover every child VmRSS sample"
            );
        }
    }

    #[test]
    fn public_outcome_fallback_keeps_a_versioned_analyze_document() {
        let bytes = br#"{"format":"filament-outcome/1","operation":"analyze","category":"success","aggregate":{"status":"complete","gaps":[]},"items":[{"request_index":0,"claim_name":"Bounded","category":"success","record":{"settled_by":"result","backend":"en-1","result":"proved","basis":{"type":"exhaustive"},"certification":"uncertified"}}],"legacy_extension":true}"#;
        let outcome = parse_product_outcome(bytes).expect("versioned public outcome is retained");
        assert_eq!(outcome["legacy_extension"], true);
        assert_eq!(outcome["format"], "filament-outcome/1");
    }

    #[test]
    fn incomplete_or_unsupported_outcomes_do_not_qualify_as_complete_results() {
        let completed = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"success",
            "aggregate": {"status":"complete", "gaps":[]},
            "items": [{"request_index":0,"category":"success", "record":{"settled_by":"result", "backend":"native", "result":"proved","basis":{"type":"exhaustive"},"certification":"uncertified"},"certificate":{"identity":{"model":"example/counter","ordinal":0,"node_id":{"ordinal":0,"package":"example/counter","path":["claim"]}}}}]
        });
        let completed_without_optional_evidence = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"success",
            "aggregate": {"status":"complete", "gaps":[]},
            "items": [{"request_index":0,"category":"success", "record":{"settled_by":"result", "backend":"native", "result":"proved","basis":{"type":"exhaustive"},"certification":"uncertified"}}]
        });
        let incomplete = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"incomplete",
            "aggregate": {"status":"incomplete", "gaps":[]},
            "items": [{"request_index":0,"category":"incomplete", "record":{"settled_by":"result", "backend":"native", "result":"incomplete"}}]
        });
        let unsupported = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"success",
            "aggregate": {"status":"complete", "gaps":[]},
            "items": [{"request_index":0,"category":"unsupported", "record":{"settled_by":"result", "backend":"native", "result":"unsupported"}}]
        });
        let inconclusive = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"success",
            "aggregate": {"status":"complete", "gaps":[]},
            "items": [{"request_index":0,"category":"success", "record":{"settled_by":"result", "backend":"native", "result":"inconclusive"}}]
        });
        let failed = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"success",
            "aggregate": {"status":"complete", "gaps":[]},
            "items": [{"request_index":0,"category":"success", "record":{"settled_by":"result", "backend":"native", "result":"failed"}}]
        });

        assert!(has_complete_analysis_result(&completed));
        assert!(has_complete_analysis_result(
            &completed_without_optional_evidence
        ));
        assert!(!has_complete_analysis_result(&incomplete));
        assert!(!has_complete_analysis_result(&unsupported));
        assert!(!has_complete_analysis_result(&inconclusive));
        assert!(!has_complete_analysis_result(&failed));
    }

    #[test]
    fn a_reproduced_not_proved_violation_is_a_settled_observation() {
        let violation = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"violation",
            "aggregate":{"status":"incomplete","gaps":[{"request_index":0,"reason":"not-proved"}]},
            "items":[{"request_index":0,"category":"violation","record":{"settled_by":"result","backend":"en-1","result":"refuted"},"counterexample":{"kind":"formula","trace":"observed","prefix":[{"state":0}],"loop":[],"initial_state":0,"trace_position":0},"replay":{"reproduced":true,"target":{"state_clause":"NotSolved"}}}]
        });
        assert!(!has_complete_analysis_result(&violation));
        assert!(has_terminal_analysis_result(&violation));
        let violation_without_optional_evidence = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"violation",
            "aggregate":{"status":"incomplete","gaps":[{"request_index":0,"reason":"not-proved"}]},
            "items":[{"request_index":0,"category":"violation","record":{"settled_by":"result","backend":"en-1","result":"refuted"},"counterexample":{"kind":"formula","trace":"observed","prefix":[{"state":0}],"loop":[],"initial_state":0,"trace_position":0}}]
        });
        assert!(has_terminal_analysis_result(
            &violation_without_optional_evidence
        ));
    }

    #[test]
    fn malformed_core_result_cannot_be_qualified_by_raw_json_extensions() {
        let malformed = br#"{"format":"filament-outcome/1","operation":"analyze","category":"success","aggregate":{"status":"complete","gaps":[]},"items":[{"category":"success","route":{"execution_class":"general"},"record":{"backend":"en-1","settled_by":"result","result":"proved"}}]}"#;
        assert!(parse_product_outcome(malformed).is_none());
        let malformed_identity = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"success",
            "aggregate":{"status":"complete","gaps":[]},
            "items":[{
                "request_index":0,"category":"success",
                "record":{"settled_by":"result","backend":"en-1","result":"proved"},
                "certificate":{"identity":{"model":"model","ordinal":0,"node_id":{"package":"pkg","path":[true],"ordinal":0}}}
            }]
        });
        assert!(!valid_core_outcome(&malformed_identity));
        let deadlock_without_root_or_position = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"violation",
            "aggregate":{"status":"incomplete","gaps":[{"request_index":0,"reason":"not-proved"}]},
            "items":[{
                "request_index":0,"category":"violation",
                "record":{"settled_by":"result","backend":"en-1","result":"refuted"},
                "counterexample":{"kind":"deadlock","trace":"model","prefix":[],"loop":[],"initial_state":null,"trace_position":null}
            }]
        });
        assert!(!valid_core_outcome(&deadlock_without_root_or_position));
        let deadlock_without_explicit_position = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"violation",
            "aggregate":{"status":"incomplete","gaps":[{"request_index":0,"reason":"not-proved"}]},
            "items":[{
                "request_index":0,"category":"violation",
                "record":{"settled_by":"result","backend":"en-1","result":"refuted"},
                "counterexample":{"kind":"deadlock","trace":"model","prefix":[],"loop":[],"initial_state":0}
            }]
        });
        assert!(!valid_core_outcome(&deadlock_without_explicit_position));
    }

    #[test]
    fn result_settled_incomplete_outcomes_keep_route_counts_and_stop_cause() {
        let stopped = json!({
            "format":"filament-outcome/1", "operation":"analyze",
            "category":"incomplete",
            "aggregate":{"status":"incomplete","gaps":[{"reason":"state-limit"}]},
            "items":[{
                "request_index":0,"claim_name":"Bounded","category":"incomplete",
                "route":{"execution_class":"general","predicate_method":"en-1-closure"},
                "accounting":{"method":"exploration"},
                "exploration":{"states":"11","transitions":"30"},
                "record":{"backend":"en-1","settled_by":"result","result":"incomplete","cause":{"code":"state-limit","setting":"max_states"}}
            }]
        });
        assert!(valid_core_outcome(&stopped));
        assert!(!has_complete_analysis_result(&stopped));
        assert!(!has_terminal_analysis_result(&stopped));
        let evidence = product_route_evidence(&stopped, &general_receipt("en-1"), "en-1", None);
        assert_eq!(evidence[0].execution_class, ProductExecutionClass::General);
        assert_eq!(evidence[0].discovered_states, Some(11));
        assert_eq!(evidence[0].transitions, Some(30));
        assert_eq!(
            evidence[0].result_cause.as_ref(),
            Some(&json!({"code":"state-limit","setting":"max_states"}))
        );
        assert!(route_evidence_is_qualified(&evidence, "en-1"));
        assert_eq!(
            outcome_result_cause(&stopped).as_deref(),
            Some("product item stopped: {\"code\":\"state-limit\",\"setting\":\"max_states\"}")
        );
    }

    #[test]
    fn tlc_reference_state_counts_parse_the_completed_count_line() {
        assert_eq!(
            parse_tlc_state_counts(
                "73 states generated, 14 distinct states found, 1 states left on queue."
            ),
            (Some(73), Some(14))
        );
    }

    #[test]
    fn product_refusal_reason_keeps_the_typed_diagnostic() {
        let refusal = json!({
            "diagnostics": [{
                "code": "invalid_model_binding",
                "message": "native-model-unit/1 requires a model unit with a domain identity"
            }]
        });
        assert_eq!(
            outcome_refusal_reason(&refusal).as_deref(),
            Some("product refusal invalid_model_binding: native-model-unit/1 requires a model unit with a domain identity")
        );
    }

    #[test]
    fn median_uses_the_live_odd_middle_sample() {
        assert_eq!(median(&[9, 1, 4, 2, 7]), Some(4));
        assert_eq!(median(&[]), None);
        assert_eq!(interquartile_range(&[9, 1, 4, 2, 7]), Some(5));
        assert_eq!(relative_mad_ppm(&[9, 1, 4, 2, 7], 4), 750_000);
    }

    #[test]
    fn planted_slowdown_fails_the_per_row_target() {
        assert!(meets_median_target(100, 100));
        assert!(!meets_median_target(101, 100));
    }
}
