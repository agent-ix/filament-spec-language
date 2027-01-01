// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run the NFR-160 candidate overlap measurement session and NFR-141 report.

use fsl_bench::package::ReplayProbeRow;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::error::Error;
use std::fmt;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

const SIZES: [usize; 3] = [1, 10, 100];
const OVERLAP_SIZES: [usize; 2] = [10, 500];
const OVERLAP_AXES: [Axis; 3] = [Axis::OverlapEmit, Axis::OverlapRead, Axis::OverlapReplay];
const AXES: [Axis; 6] = [
    Axis::PackageEmit,
    Axis::PackageRead,
    Axis::ReplayRequest,
    Axis::OverlapEmit,
    Axis::OverlapRead,
    Axis::OverlapReplay,
];
const ROUNDS: u8 = 3;
const MARKER: &str = "package-run-start-nanos";
const BENCHMARK_PROFILE: &str = "benchmark";

/// One side of the A/B session.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
enum Side {
    A,
    B,
}

impl fmt::Display for Side {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::A => "A",
            Self::B => "B",
        })
    }
}

/// A timed package axis, named as its Criterion benchmark group.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
enum Axis {
    #[serde(rename = "package/emit")]
    PackageEmit,
    #[serde(rename = "package/read")]
    PackageRead,
    #[serde(rename = "replay/request")]
    ReplayRequest,
    #[serde(rename = "package/overlap/emit")]
    OverlapEmit,
    #[serde(rename = "package/overlap/read")]
    OverlapRead,
    #[serde(rename = "package/overlap/replay")]
    OverlapReplay,
}

impl Axis {
    fn name(self) -> &'static str {
        match self {
            Self::PackageEmit => "package/emit",
            Self::PackageRead => "package/read",
            Self::ReplayRequest => "replay/request",
            Self::OverlapEmit => "package/overlap/emit",
            Self::OverlapRead => "package/overlap/read",
            Self::OverlapReplay => "package/overlap/replay",
        }
    }

    /// The axis a command-line word names.
    #[ix_trace_rs::string_edge]
    fn parse(word: &str) -> Option<Self> {
        AXES.into_iter().find(|axis| axis.name() == word)
    }

    /// The unit one estimate of this axis is measured in.
    fn unit(self) -> &'static str {
        match self {
            Self::ReplayRequest => "ms/request",
            Self::PackageEmit | Self::PackageRead | Self::OverlapEmit | Self::OverlapRead => {
                "ms/package"
            }
            Self::OverlapReplay => "ms/request",
        }
    }

    /// Whether the report fits a M=1->10->100 scaling exponent to this axis.
    fn has_scaling_exponent(self) -> bool {
        matches!(self, Self::PackageEmit | Self::PackageRead)
    }

    fn sizes(self) -> &'static [usize] {
        match self {
            Self::OverlapEmit | Self::OverlapRead | Self::OverlapReplay => &OVERLAP_SIZES,
            Self::PackageEmit | Self::PackageRead | Self::ReplayRequest => &SIZES,
        }
    }

    fn criterion_label(self, size: usize) -> String {
        match self {
            Self::OverlapEmit | Self::OverlapRead | Self::OverlapReplay => match size {
                10 => "10-sum2500-let2500",
                500 => "500-sum10000-let5000",
                _ => return size.to_string(),
            }
            .to_owned(),
            Self::PackageEmit | Self::PackageRead | Self::ReplayRequest => size.to_string(),
        }
    }
}

impl fmt::Display for Axis {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.name())
    }
}

/// One per-cell A/B measurement: a timed axis, or the replay/request peak
/// RSS probe.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Cell {
    Timing(Axis),
    Rss,
}

impl Cell {
    /// The cell a command-line word names: an axis name, or `rss`.
    #[ix_trace_rs::string_edge]
    fn parse(word: &str) -> Option<Self> {
        if word == "rss" {
            Some(Self::Rss)
        } else {
            Axis::parse(word).map(Self::Timing)
        }
    }
}

impl fmt::Display for Cell {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Timing(axis) => axis.fmt(formatter),
            Self::Rss => formatter.write_str("rss"),
        }
    }
}

/// The Cargo target kinds this report builds.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "kebab-case")]
enum TargetKind {
    Bench,
    Bin,
    #[serde(other)]
    Other,
}

impl fmt::Display for TargetKind {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Bench => "bench",
            Self::Bin => "bin",
            Self::Other => "other",
        })
    }
}

/// The Cargo `--message-format=json` messages this report reads. Cargo owns
/// this extensible format; only the fields used here are read.
#[derive(Deserialize)]
#[serde(tag = "reason", rename_all = "kebab-case")]
enum CargoMessage {
    CompilerArtifact {
        target: CargoTarget,
        executable: Option<PathBuf>,
    },
    #[serde(other)]
    Other,
}

#[derive(Deserialize)]
struct CargoTarget {
    name: String,
    kind: Vec<TargetKind>,
}

#[ix_trace_rs::string_edge]
fn main() -> Result<(), Box<dyn Error>> {
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("target"));
    run(&target, std::env::args().skip(1))
}

#[ix_trace_rs::string_edge]
fn run(target: &Path, arguments: impl Iterator<Item = String>) -> Result<(), Box<dyn Error>> {
    let mut arguments = arguments;
    match arguments.next().as_deref().ok_or_else(|| {
        io::Error::other(
            "expected start, report, run-candidate, report-candidate, or a supported package report command",
        )
    })? {
        "start" => {
            fs::create_dir_all(target)?;
            let probe_report = target.join("package-probe-report");
            if probe_report.exists() {
                fs::remove_dir_all(probe_report)?;
            }
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)?
                .as_nanos();
            fs::write(target.join(MARKER), nanos.to_string())?;
            Ok(())
        }
        "report" => report_single(target, None),
        "report-axis" => {
            let word = arguments
                .next()
                .ok_or_else(|| io::Error::other("report-axis requires one axis name"))?;
            let axis = Axis::parse(&word)
                .ok_or_else(|| io::Error::other(format!("unknown package axis: {word}")))?;
            report_single(target, Some(axis))
        }
        "run-candidate" => {
            let bench_target = required_path(&mut arguments, "candidate Criterion target directory")?;
            let probe_target = required_path(&mut arguments, "candidate probe target directory")?;
            let result_path = required_path(&mut arguments, "candidate result file")?;
            let session_id = read_session_id(target).map_err(io::Error::other)?;
            run_candidate(&bench_target, &probe_target, &result_path, &session_id)
                .map_err(io::Error::other)?;
            Ok(())
        }
        "report-candidate" => {
            let result_path = required_path(&mut arguments, "candidate result file")?;
            let results = read_candidate_results(&result_path).map_err(io::Error::other)?;
            report_candidate(&results).map_err(io::Error::other)?;
            Ok(())
        }
        "run-ab" => {
            let a_bench_target = required_path(&mut arguments, "A Criterion target directory")?;
            let b_bench_target = required_path(&mut arguments, "B Criterion target directory")?;
            let a_probe_target = required_path(&mut arguments, "A probe target directory")?;
            let b_probe_target = required_path(&mut arguments, "B probe target directory")?;
            let a_result = required_path(&mut arguments, "A result file")?;
            let b_result = required_path(&mut arguments, "B result file")?;
            let session_id = read_session_id(target).map_err(io::Error::other)?;
            run_ab(
                &a_bench_target,
                &b_bench_target,
                &a_probe_target,
                &b_probe_target,
                &a_result,
                &b_result,
                &session_id,
            )
            .map_err(io::Error::other)?;
            Ok(())
        }
        "run-ab-resume" => {
            let b_bench_target = required_path(&mut arguments, "B Criterion target directory")?;
            let b_probe_target = required_path(&mut arguments, "B probe target directory")?;
            let a_result = required_path(&mut arguments, "A result file")?;
            let b_result = required_path(&mut arguments, "B result file")?;
            let session_id = read_session_id(target).map_err(io::Error::other)?;
            let b_bench = recorded_artifact(&b_bench_target, "package-bench-executable")?;
            let b_probe = recorded_artifact(&b_probe_target, "package-probe-executable")?;
            resume_b_round(&a_result, &b_result, &session_id, |side, round| {
                debug_assert_eq!(side, Side::B);
                debug_assert_eq!(round, ROUNDS);
                run_side_round(
                    Side::B,
                    ROUNDS,
                    &SideRoundPaths {
                        bench: &b_bench,
                        probe: &b_probe,
                        criterion_home: &b_result.with_extension("criterion"),
                        result_path: &b_result,
                    },
                    RoundSelection {
                        axis_filters: &OVERLAP_AXES.map(|axis| (axis, axis.name())),
                        sizes: &OVERLAP_SIZES,
                        include_replay_probes: true,
                        candidate_timing: false,
                    },
                )
            })
            .map_err(io::Error::other)?;
            Ok(())
        }
        "run-ab-cell" => {
            let word = arguments
                .next()
                .ok_or_else(|| io::Error::other("run-ab-cell requires an axis or rss"))?;
            let cell = Cell::parse(&word).ok_or_else(|| {
                io::Error::other(format!(
                    "unknown package axis {word:?}; expected one of {:?} or rss",
                    OVERLAP_AXES.map(Axis::name)
                ))
            })?;
            let size = arguments
                .next()
                .ok_or_else(|| io::Error::other("run-ab-cell requires M"))?
                .parse::<usize>()?;
            let a_bench_target = required_path(&mut arguments, "A Criterion target directory")?;
            let b_bench_target = required_path(&mut arguments, "B Criterion target directory")?;
            let a_probe_target = required_path(&mut arguments, "A probe target directory")?;
            let b_probe_target = required_path(&mut arguments, "B probe target directory")?;
            let a_results_dir = required_path(&mut arguments, "A results directory")?;
            let b_results_dir = required_path(&mut arguments, "B results directory")?;
            run_ab_cell(
                cell,
                size,
                &CellSide {
                    bench_target: &a_bench_target,
                    probe_target: &a_probe_target,
                    results_dir: &a_results_dir,
                },
                &CellSide {
                    bench_target: &b_bench_target,
                    probe_target: &b_probe_target,
                    results_dir: &b_results_dir,
                },
                target,
            )
            .map_err(io::Error::other)?;
            Ok(())
        }
        command @ ("build-bench" | "build-probe" | "build-owner-probe") => {
            let target = required_path(&mut arguments, "artifact target directory")?;
            let (cargo_args, name, kind, filename) = if command == "build-bench" {
                (
                    &["-p", "fsl-bench", "--bench", "package"][..],
                    "package",
                    TargetKind::Bench,
                    "package-bench-executable",
                )
            } else if command == "build-owner-probe" {
                (
                    &[
                        "-p", "fsl-bench", "--features", "writer-owner-profile,counters",
                        "--bin", "writer-owner-profile",
                    ][..],
                    "writer-owner-profile",
                    TargetKind::Bin,
                    "package-owner-probe-executable",
                )
            } else {
                (
                    &[
                        "-p",
                        "fsl-bench",
                        "--features",
                        "counters,heap-probe",
                        "--bin",
                        "fsl-bench-probe",
                    ][..],
                    "fsl-bench-probe",
                    TargetKind::Bin,
                    "package-probe-executable",
                )
            };
            let executable =
                build_artifact(&target, cargo_args, name, kind).map_err(io::Error::other)?;
            fs::create_dir_all(&target)?;
            fs::write(
                target.join(filename),
                executable.to_string_lossy().as_bytes(),
            )?;
            println!("{}", executable.display());
            Ok(())
        }
        "report-ab" => {
            let a_result = required_path(&mut arguments, "A result file")?;
            let b_result = required_path(&mut arguments, "B result file")?;
            report_ab_files(&a_result, &b_result).map_err(io::Error::other)?;
            Ok(())
        }
        "report-ab-aggregate" => {
            let a_results_dir = required_path(&mut arguments, "A results directory")?;
            let b_results_dir = required_path(&mut arguments, "B results directory")?;
            report_ab_aggregate(&a_results_dir, &b_results_dir, target)
                .map_err(io::Error::other)?;
            Ok(())
        }
        command => Err(io::Error::other(format!("unknown command: {command}")).into()),
    }
}

fn required_path(
    arguments: &mut impl Iterator<Item = String>,
    label: &str,
) -> Result<PathBuf, io::Error> {
    arguments
        .next()
        .map(PathBuf::from)
        .ok_or_else(|| io::Error::other(format!("missing {label}")))
}

/// One side's recorded build targets and the directory its per-cell results go to.
struct CellSide<'a> {
    bench_target: &'a Path,
    probe_target: &'a Path,
    results_dir: &'a Path,
}

/// The executables one side's round runs and the paths it writes.
#[derive(Clone, Copy)]
struct SideRoundPaths<'a> {
    bench: &'a Path,
    probe: &'a Path,
    criterion_home: &'a Path,
    result_path: &'a Path,
}

/// The Criterion filters and sizes a round measures, and whether it runs the replay RSS probes.
#[derive(Clone, Copy)]
struct RoundSelection<'a> {
    axis_filters: &'a [(Axis, &'a str)],
    sizes: &'a [usize],
    include_replay_probes: bool,
    candidate_timing: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct SideResults {
    side: Side,
    session_id: String,
    host: String,
    build_profile: String,
    rounds: Vec<RoundResult>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct CandidateResults {
    session_id: String,
    host: String,
    build_profile: String,
    rounds: Vec<RoundResult>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct LoadAverage {
    one_minute: f64,
    five_minutes: f64,
    fifteen_minutes: f64,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct RoundResult {
    number: u8,
    load_before: Measurement<LoadAverage>,
    load_after: Measurement<LoadAverage>,
    axes: BTreeMap<Axis, BTreeMap<usize, Measurement<CriterionEstimate>>>,
    probes: BTreeMap<usize, Measurement<ProbeEstimate>>,
    #[serde(default)]
    overlap_probe_output: BTreeMap<Axis, BTreeMap<usize, Measurement<String>>>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct Measurement<T> {
    value: Option<T>,
    error: Option<String>,
    output: Option<String>,
}

impl<T> Measurement<T> {
    fn success(value: T) -> Self {
        Self {
            value: Some(value),
            error: None,
            output: None,
        }
    }

    fn failure(error: impl Into<String>, output: impl Into<String>) -> Self {
        Self {
            value: None,
            error: Some(error.into()),
            output: Some(output.into()),
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct CriterionEstimate {
    milliseconds: f64,
    ci_lower_milliseconds: f64,
    ci_upper_milliseconds: f64,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct ProbeEstimate {
    milliseconds: f64,
    peak_rss_kib: u64,
    parse_calls_per_source_document: u64,
    source_documents: u64,
}

#[implements("NFR-160-AC-1")]
fn run_candidate(
    bench_target: &Path,
    probe_target: &Path,
    result_path: &Path,
    session_id: &str,
) -> Result<(), String> {
    if result_path.exists() {
        return Err("refusing to overwrite the existing candidate result file".to_owned());
    }
    let bench = recorded_artifact(bench_target, "package-bench-executable")?;
    let probe = recorded_artifact(probe_target, "package-owner-probe-executable")?;
    let criterion_home = result_path.with_extension("criterion");
    if let Some(parent) = criterion_home.parent() {
        fs::create_dir_all(parent)
            .map_err(|error| format!("create {}: {error}", parent.display()))?;
    }
    fs::create_dir(&criterion_home)
        .map_err(|error| format!("create candidate Criterion directory: {error}"))?;
    let mut results = CandidateResults {
        session_id: session_id.to_owned(),
        host: host_identity(),
        build_profile: BENCHMARK_PROFILE.to_owned(),
        rounds: Vec::new(),
    };
    persist_candidate_results(result_path, &results)?;
    let axis_filters = OVERLAP_AXES.map(|axis| (axis, axis.name()));
    for round in 1..=ROUNDS {
        results.rounds.push(run_side_round(
            Side::B,
            round,
            &SideRoundPaths {
                bench: &bench,
                probe: &probe,
                criterion_home: &criterion_home,
                result_path,
            },
            RoundSelection {
                axis_filters: &axis_filters,
                sizes: &OVERLAP_SIZES,
                include_replay_probes: false,
                candidate_timing: true,
            },
        ));
        persist_candidate_results(result_path, &results)?;
        validate_candidate_round(&results.rounds[usize::from(round - 1)])?;
    }
    report_candidate(&results)
}

fn persist_candidate_results(path: &Path, results: &CandidateResults) -> Result<(), String> {
    let bytes = serde_json::to_vec_pretty(results)
        .map_err(|error| format!("serialize {}: {error}", path.display()))?;
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|error| format!("create {}: {error}", parent.display()))?;
    }
    let temporary = path.with_extension("json.tmp");
    fs::write(&temporary, bytes)
        .map_err(|error| format!("write {}: {error}", temporary.display()))?;
    fs::rename(&temporary, path).map_err(|error| {
        format!(
            "rename {} to {}: {error}",
            temporary.display(),
            path.display()
        )
    })
}

fn read_candidate_results(path: &Path) -> Result<CandidateResults, String> {
    let bytes = fs::read(path).map_err(|error| format!("read {}: {error}", path.display()))?;
    serde_json::from_slice(&bytes).map_err(|error| format!("decode {}: {error}", path.display()))
}

#[implements("NFR-160-AC-1")]
fn report_candidate(results: &CandidateResults) -> Result<(), String> {
    if results.rounds.len() != usize::from(ROUNDS) {
        return Err(format!(
            "candidate has {} complete rounds, expected {ROUNDS}",
            results.rounds.len()
        ));
    }
    for (index, round) in results.rounds.iter().enumerate() {
        if round.number != u8::try_from(index + 1).unwrap_or(u8::MAX) {
            return Err("candidate rounds are missing or unordered".to_owned());
        }
        validate_candidate_round(round)?;
        println!(
            "candidate round={} load={:?}->{:?}",
            round.number, round.load_before.value, round.load_after.value
        );
    }
    println!(
        "candidate host={} profile={} session={} rounds={}",
        results.host,
        results.build_profile,
        results.session_id,
        results.rounds.len()
    );
    for axis in OVERLAP_AXES {
        for size in OVERLAP_SIZES {
            let estimates = results
                .rounds
                .iter()
                .map(|round| {
                    round
                        .axes
                        .get(&axis)
                        .and_then(|sizes| sizes.get(&size))
                        .and_then(|measurement| measurement.value.as_ref())
                        .ok_or_else(|| format!("missing {axis} M={size} candidate estimate"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let milliseconds = estimates
                .iter()
                .map(|estimate| estimate.milliseconds)
                .collect::<Vec<_>>();
            let (models, sum_additions, let_bindings) = workload(size)?;
            println!(
                "candidate timing phase={axis} models={models} sum_additions={sum_additions} let_bindings={let_bindings} side_observations_ms={milliseconds:?} median_ms={:.6} host={} profile={}",
                median(&milliseconds),
                results.host,
                results.build_profile
            );
            let output = candidate_measurement(
                &results.rounds[0].overlap_probe_output,
                axis,
                size,
                "owner probe",
            )?;
            let (phase, temporal) = candidate_probe_lines(output, axis, size)?;
            println!("candidate owner-observation phase={axis} models={models} sum_additions={sum_additions} let_bindings={let_bindings} host={} profile={} output={phase}", results.host, results.build_profile);
            if let Some(temporal) = temporal {
                println!("candidate temporal-clause-observation models={models} host={} profile={} output={temporal}", results.host, results.build_profile);
            }
            for stage in candidate_stages(axis) {
                let samples = results
                    .rounds
                    .iter()
                    .map(|round| stage_wall_time(&round.axes[&axis][&size], stage, size))
                    .collect::<Result<Vec<_>, _>>()?;
                println!("candidate stage={stage} models={models} wall_observations_ms={samples:?} median_ms={:.6}", median(&samples));
            }
            for line in output.lines().filter(|line| {
                line.starts_with("candidate-stage-owner ")
                    || line.starts_with("worker-transport-size ")
                    || line.starts_with("owner_order=")
                    || line.starts_with("owner-at-peak ")
                    || line.starts_with("clause-root-reuse ")
            }) {
                println!("{line}");
            }
        }
    }
    Ok(())
}

fn candidate_stages(axis: Axis) -> &'static [&'static str] {
    match axis {
        Axis::OverlapRead => &["evaluation-view", "private-transport"],
        Axis::OverlapReplay => &["request-decode", "replay-execution"],
        _ => &[],
    }
}

fn stage_wall_time(
    measurement: &Measurement<CriterionEstimate>,
    stage: &str,
    size: usize,
) -> Result<f64, String> {
    let prefix = format!("candidate-stage phase={stage} M={size} wall_ms=");
    measurement
        .output
        .as_deref()
        .into_iter()
        .flat_map(str::lines)
        .find_map(|line| line.strip_prefix(&prefix))
        .and_then(|value| value.parse::<f64>().ok())
        .filter(|value| value.is_finite() && *value >= 0.0)
        .ok_or_else(|| format!("missing {stage} M={size} candidate timing"))
}

fn validate_candidate_round(round: &RoundResult) -> Result<(), String> {
    for (side, load) in [("before", &round.load_before), ("after", &round.load_after)] {
        if let Some(error) = &load.error {
            return Err(format!("round {} load {side}: {error}", round.number));
        }
    }
    for axis in OVERLAP_AXES {
        for size in OVERLAP_SIZES {
            candidate_measurement(&round.axes, axis, size, "timing")
                .map_err(|error| format!("round {}: {error}", round.number))?;
            for stage in candidate_stages(axis) {
                stage_wall_time(&round.axes[&axis][&size], stage, size)?;
            }
            if round.number != 1 {
                continue;
            }
            let output =
                candidate_measurement(&round.overlap_probe_output, axis, size, "owner probe")?;
            let (phase, temporal) = candidate_probe_lines(output, axis, size)?;
            validate_owner_peak(output, phase, "phase_peak_bytes")?;
            if let Some(temporal) = temporal {
                validate_owner_peak(output, temporal, "temporal_phase_peak_bytes")?;
            }
            for stage in candidate_stages(axis) {
                let prefix = format!("candidate-stage-owner phase={stage} M={size} ");
                let line = output
                    .lines()
                    .find(|line| line.starts_with(&prefix))
                    .ok_or_else(|| format!("missing {stage} M={size} owner observation"))?;
                validate_probe_line(line, "phase_live_bytes", "phase_peak_bytes")?;
                validate_owner_peak(output, line, "phase_peak_bytes")?;
            }
            if axis == Axis::OverlapRead {
                let prefix = format!("clause-root-reuse M={size} ");
                let reuse = output
                    .lines()
                    .find(|line| line.starts_with(&prefix))
                    .ok_or_else(|| format!("missing M={size} clause-root reuse observation"))?;
                if output_metric(reuse, "cold_graph_builds")? < 1.0
                    || output_metric(reuse, "warm_graph_builds")? != 0.0
                    || output_metric(reuse, "hits")? < 1.0
                {
                    return Err(format!(
                        "M={size} clause-root reuse did not avoid graph reconstruction"
                    ));
                }
            }
        }
    }
    Ok(())
}

fn validate_owner_peak(probe: &str, phase: &str, peak_metric: &str) -> Result<(), String> {
    let (label, _) = phase
        .split_once(" wall_ms=")
        .ok_or_else(|| format!("missing owner phase label: {phase}"))?;
    let prefix = format!("owner-at-peak {label} live_at_peak=");
    let vector = probe
        .lines()
        .find_map(|line| line.strip_prefix(&prefix))
        .ok_or_else(|| format!("missing owner split for {label}"))?;
    let owner_bytes: Vec<u64> = serde_json::from_str(vector)
        .map_err(|error| format!("invalid owner split for {label}: {error}"))?;
    let sum = owner_bytes
        .iter()
        .try_fold(0_u64, |total, bytes| total.checked_add(*bytes));
    if owner_bytes.is_empty()
        || sum.map(|bytes| bytes as f64) != Some(output_metric(phase, peak_metric)?)
    {
        return Err(format!(
            "owner split does not account for the co-resident peak for {label}"
        ));
    }
    Ok(())
}

fn candidate_probe_lines(
    output: &str,
    axis: Axis,
    size: usize,
) -> Result<(&str, Option<&str>), String> {
    let (_, additions, bindings) = workload(size)?;
    let expected =
        format!("axis={axis} M={size} sum_additions={additions} let_bindings={bindings} ");
    let phase = output
        .lines()
        .find(|line| line.starts_with(&expected))
        .ok_or_else(|| format!("missing {axis} M={size} phase observation"))?;
    validate_probe_line(phase, "phase_live_bytes", "phase_peak_bytes")?;
    let temporal = if matches!(axis, Axis::OverlapReplay) {
        let line = output
            .lines()
            .find(|line| line.starts_with("temporal-clause-phase route=ClauseRunRequest::SampledTemporal trace=Timestamped "))
            .ok_or_else(|| format!("M={size} replay omitted timestamped ClauseRun observation"))?;
        validate_probe_line(
            line,
            "temporal_phase_live_bytes",
            "temporal_phase_peak_bytes",
        )?;
        Some(line)
    } else {
        None
    };
    Ok((phase, temporal))
}

fn validate_probe_line(line: &str, live: &str, peak: &str) -> Result<(), String> {
    if !line
        .split_whitespace()
        .any(|field| field == "succeeded=true")
    {
        return Err(format!("owner probe did not succeed: {line}"));
    }
    for metric in [live, peak, "peak_rss_kib", "wall_ms"] {
        let value = output_metric(line, metric)?;
        if !value.is_finite() || (metric != live && value < 0.0) {
            return Err(format!("owner probe has invalid {metric}: {line}"));
        }
    }
    Ok(())
}

fn candidate_measurement<'a, T>(
    measurements: &'a BTreeMap<Axis, BTreeMap<usize, Measurement<T>>>,
    axis: Axis,
    size: usize,
    label: &str,
) -> Result<&'a T, String> {
    let measurement = measurements
        .get(&axis)
        .and_then(|sizes| sizes.get(&size))
        .ok_or_else(|| format!("missing {axis} M={size} {label}"))?;
    measurement.value.as_ref().ok_or_else(|| {
        let error = measurement.error.as_deref().unwrap_or("no measurement");
        let output = measurement.output.as_deref().unwrap_or_default();
        format!("{axis} M={size} {label}: {error}; {output}")
    })
}

fn workload(size: usize) -> Result<(usize, usize, usize), String> {
    fsl_bench::package::OVERLAP_WORKLOADS
        .into_iter()
        .find(|(models, _, _)| *models == size)
        .ok_or_else(|| format!("M={size} has no TC-3321 endpoint workload"))
}

fn output_metric(output: &str, metric: &str) -> Result<f64, String> {
    output
        .split_whitespace()
        .filter_map(|token| token.split_once('='))
        .find(|(name, _)| *name == metric)
        .ok_or_else(|| format!("owner probe has no {metric}: {output}"))?
        .1
        .parse::<f64>()
        .map_err(|error| format!("owner probe {metric} is invalid: {error}"))
}

#[implements("NFR-160-AC-1")]
fn run_ab(
    a_bench_target: &Path,
    b_bench_target: &Path,
    a_probe_target: &Path,
    b_probe_target: &Path,
    a_result_path: &Path,
    b_result_path: &Path,
    session_id: &str,
) -> Result<(), String> {
    if a_result_path.exists() || b_result_path.exists() {
        return Err(
            "refusing to overwrite existing A/B result files; start a new session with new paths"
                .to_owned(),
        );
    }
    let a_bench = recorded_artifact(a_bench_target, "package-bench-executable")?;
    let b_bench = recorded_artifact(b_bench_target, "package-bench-executable")?;
    let a_probe = recorded_artifact(a_probe_target, "package-probe-executable")?;
    let b_probe = recorded_artifact(b_probe_target, "package-probe-executable")?;
    let mut a_results = SideResults {
        side: Side::A,
        session_id: session_id.to_owned(),
        host: host_identity(),
        build_profile: BENCHMARK_PROFILE.to_owned(),
        rounds: Vec::new(),
    };
    let mut b_results = SideResults {
        side: Side::B,
        session_id: session_id.to_owned(),
        host: host_identity(),
        build_profile: BENCHMARK_PROFILE.to_owned(),
        rounds: Vec::new(),
    };
    let a_criterion_home = a_result_path.with_extension("criterion");
    let b_criterion_home = b_result_path.with_extension("criterion");
    fs::create_dir_all(&a_criterion_home)
        .map_err(|error| format!("create A Criterion directory: {error}"))?;
    fs::create_dir_all(&b_criterion_home)
        .map_err(|error| format!("create B Criterion directory: {error}"))?;
    let axis_filters = OVERLAP_AXES.map(|axis| (axis, axis.name()));
    let mut run_round = |side: Side, round: u8| match side {
        Side::A => run_side_round(
            side,
            round,
            &SideRoundPaths {
                bench: &a_bench,
                probe: &a_probe,
                criterion_home: &a_criterion_home,
                result_path: a_result_path,
            },
            RoundSelection {
                axis_filters: &axis_filters,
                sizes: &OVERLAP_SIZES,
                include_replay_probes: true,
                candidate_timing: false,
            },
        ),
        Side::B => run_side_round(
            side,
            round,
            &SideRoundPaths {
                bench: &b_bench,
                probe: &b_probe,
                criterion_home: &b_criterion_home,
                result_path: b_result_path,
            },
            RoundSelection {
                axis_filters: &axis_filters,
                sizes: &OVERLAP_SIZES,
                include_replay_probes: true,
                candidate_timing: false,
            },
        ),
    };
    run_scheduled_rounds(
        a_result_path,
        b_result_path,
        &mut a_results,
        &mut b_results,
        &mut run_round,
    )
}

#[implements("NFR-160-AC-1")]
fn resume_b_round(
    a_result_path: &Path,
    b_result_path: &Path,
    active_session_id: &str,
    mut run_round: impl FnMut(Side, u8) -> RoundResult,
) -> Result<(), String> {
    let a = read_results(a_result_path)?;
    let mut b = read_results(b_result_path)?;
    validate_resume_prefix(&a, Side::A, usize::from(ROUNDS))?;
    validate_resume_prefix(&b, Side::B, usize::from(ROUNDS - 1))?;
    if a.session_id != b.session_id {
        return Err("A/B session ids differ".to_owned());
    }
    if a.session_id != active_session_id {
        return Err(format!(
            "results belong to session {}, active session is {active_session_id}",
            a.session_id
        ));
    }

    let final_round = run_round(Side::B, ROUNDS);
    if final_round.number != ROUNDS {
        return Err(format!(
            "resume runner returned B round {}, expected {ROUNDS}",
            final_round.number
        ));
    }
    b.rounds.push(final_round);
    persist_results(b_result_path, &b)
}

fn validate_resume_prefix(
    results: &SideResults,
    side: Side,
    expected_len: usize,
) -> Result<(), String> {
    if results.side != side {
        return Err(format!(
            "result identifies side {}, expected {side}",
            results.side
        ));
    }
    if results.rounds.len() != expected_len {
        return Err(format!(
            "side {side} has {} rounds, expected {expected_len}",
            results.rounds.len()
        ));
    }
    for (index, round) in results.rounds.iter().enumerate() {
        let expected = u8::try_from(index + 1).unwrap_or(u8::MAX);
        if round.number != expected {
            return Err(format!("side {side} has missing or unordered rounds"));
        }
    }
    Ok(())
}

fn read_session_id(target: &Path) -> Result<String, String> {
    fs::read_to_string(target.join(MARKER))
        .map_err(|error| format!("read A/B session marker: {error}; run start first"))
}

fn cell_filename(cell: Cell, size: usize) -> String {
    let label = match cell {
        Cell::Rss => "replay-request-rss".to_owned(),
        Cell::Timing(axis) => axis.name().replace('/', "-"),
    };
    format!("{label}-m-{size}.json")
}

#[implements("NFR-160-AC-1")]
fn run_ab_cell(
    cell: Cell,
    size: usize,
    a_side: &CellSide<'_>,
    b_side: &CellSide<'_>,
    target: &Path,
) -> Result<(), String> {
    let allowed_sizes = match cell {
        Cell::Rss => &OVERLAP_SIZES[..],
        Cell::Timing(axis) if OVERLAP_AXES.contains(&axis) => axis.sizes(),
        Cell::Timing(_) => &[][..],
    };
    if !allowed_sizes.contains(&size) {
        return Err(format!(
            "unsupported M={size} for {cell}; expected one of {allowed_sizes:?}"
        ));
    }
    let axis_filters = match cell {
        Cell::Rss => Vec::new(),
        Cell::Timing(axis) => vec![(axis, axis.name())],
    };
    let sizes = [size];
    let include_replay_probes = cell == Cell::Rss;
    let a_path = a_side.results_dir.join(cell_filename(cell, size));
    let b_path = b_side.results_dir.join(cell_filename(cell, size));
    if a_path.exists() || b_path.exists() {
        return Err(format!(
            "refusing to overwrite per-cell result files: {} and {}",
            a_path.display(),
            b_path.display()
        ));
    }
    let session_id = read_session_id(target)?;
    let a_bench = recorded_artifact(a_side.bench_target, "package-bench-executable")?;
    let b_bench = recorded_artifact(b_side.bench_target, "package-bench-executable")?;
    let a_probe = recorded_artifact(a_side.probe_target, "package-probe-executable")?;
    let b_probe = recorded_artifact(b_side.probe_target, "package-probe-executable")?;
    let a_criterion_home = a_path.with_extension("criterion");
    let b_criterion_home = b_path.with_extension("criterion");
    if !include_replay_probes {
        fs::create_dir_all(&a_criterion_home)
            .map_err(|error| format!("create A Criterion directory: {error}"))?;
        fs::create_dir_all(&b_criterion_home)
            .map_err(|error| format!("create B Criterion directory: {error}"))?;
    }
    let mut a_results = SideResults {
        side: Side::A,
        session_id: session_id.clone(),
        host: host_identity(),
        build_profile: BENCHMARK_PROFILE.to_owned(),
        rounds: Vec::new(),
    };
    let mut b_results = SideResults {
        side: Side::B,
        session_id,
        host: host_identity(),
        build_profile: BENCHMARK_PROFILE.to_owned(),
        rounds: Vec::new(),
    };
    let run_round = |side: Side, round: u8| {
        let (bench, probe, criterion_home, result_path) = match side {
            Side::A => (&a_bench, &a_probe, &a_criterion_home, &a_path),
            Side::B => (&b_bench, &b_probe, &b_criterion_home, &b_path),
        };
        run_side_round(
            side,
            round,
            &SideRoundPaths {
                bench,
                probe,
                criterion_home,
                result_path,
            },
            RoundSelection {
                axis_filters: &axis_filters,
                sizes: &sizes,
                include_replay_probes,
                candidate_timing: false,
            },
        )
    };
    reserve_results(&a_path, &a_results)?;
    reserve_results(&b_path, &b_results)?;
    for round in 1..=ROUNDS {
        a_results.rounds.push(run_round(Side::A, round));
        persist_results(&a_path, &a_results)?;
        b_results.rounds.push(run_round(Side::B, round));
        persist_results(&b_path, &b_results)?;
    }
    validate_cell(&a_results, Side::A, cell, size)?;
    validate_cell(&b_results, Side::B, cell, size)?;
    let mut failures = Vec::new();
    match cell {
        Cell::Rss => {
            probe_values(&a_results, size, &mut failures);
            probe_values(&b_results, size, &mut failures);
        }
        Cell::Timing(axis) => {
            metric_values(&a_results, axis, size, &mut failures);
            metric_values(&b_results, axis, size, &mut failures);
        }
    }
    for results in [&a_results, &b_results] {
        for round in &results.rounds {
            for (name, measurement) in
                [("before", &round.load_before), ("after", &round.load_after)]
            {
                if let Some(error) = &measurement.error {
                    failures.push(format!(
                        "side {} round {} load {name}: {error}",
                        results.side, round.number
                    ));
                }
            }
        }
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "{} per-cell A/B failures; results retained: {}",
            failures.len(),
            failures.join("; ")
        ))
    }
}

#[implements("NFR-160-AC-1")]
fn report_ab_aggregate(
    a_results_dir: &Path,
    b_results_dir: &Path,
    target: &Path,
) -> Result<(), String> {
    let active_session_id = read_session_id(target)?;
    let mut a = empty_side(Side::A, String::new());
    let mut b = empty_side(Side::B, String::new());
    let mut seen_a = BTreeMap::new();
    let mut seen_b = BTreeMap::new();
    for (cell, size) in OVERLAP_AXES
        .into_iter()
        .flat_map(|axis| {
            axis.sizes()
                .iter()
                .copied()
                .map(move |size| (Cell::Timing(axis), size))
        })
        .chain(std::iter::once_with(|| (Cell::Rss, 0)))
    {
        let single = [size];
        let sizes: &[usize] = match cell {
            Cell::Rss => &OVERLAP_SIZES,
            Cell::Timing(_) => &single,
        };
        for &size in sizes {
            let filename = cell_filename(cell, size);
            let a_path = a_results_dir.join(&filename);
            let b_path = b_results_dir.join(&filename);
            let a_cell = read_results(&a_path)?;
            let b_cell = read_results(&b_path)?;
            validate_cell(&a_cell, Side::A, cell, size)?;
            validate_cell(&b_cell, Side::B, cell, size)?;
            if a_cell.session_id != b_cell.session_id {
                return Err(format!("A/B session ids differ for {filename}"));
            }
            if a_cell.session_id != active_session_id {
                return Err(format!(
                    "{filename} belongs to session {}, active session is {}",
                    a_cell.session_id, active_session_id
                ));
            }
            for round in 0..usize::from(ROUNDS) {
                println!(
                    "cell={cell} M={size} round={} A_load={:?}->{:?} B_load={:?}->{:?}",
                    round + 1,
                    a_cell.rounds[round].load_before.value,
                    a_cell.rounds[round].load_after.value,
                    b_cell.rounds[round].load_before.value,
                    b_cell.rounds[round].load_after.value
                );
            }
            for results in [&a_cell, &b_cell] {
                if results
                    .rounds
                    .iter()
                    .any(|round| round.axes.len() + usize::from(!round.probes.is_empty()) != 1)
                {
                    return Err(format!(
                        "{filename} contains data outside its selected cell"
                    ));
                }
            }
            if a.session_id.is_empty() {
                a.session_id = a_cell.session_id.clone();
                b.session_id = b_cell.session_id.clone();
                a.host = a_cell.host.clone();
                b.host = b_cell.host.clone();
                a.build_profile = a_cell.build_profile.clone();
                b.build_profile = b_cell.build_profile.clone();
            } else if a.session_id != a_cell.session_id || b.session_id != b_cell.session_id {
                return Err(format!(
                    "per-cell files belong to different sessions at {filename}"
                ));
            } else if a.host != a_cell.host
                || b.host != b_cell.host
                || a.build_profile != a_cell.build_profile
                || b.build_profile != b_cell.build_profile
            {
                return Err(format!(
                    "per-cell files have inconsistent hosts or build profiles at {filename}"
                ));
            }
            merge_cell(&mut a, &a_cell, cell, size)?;
            merge_cell(&mut b, &b_cell, cell, size)?;
            *seen_a.entry(filename.clone()).or_insert(0usize) += 1;
            *seen_b.entry(filename).or_insert(0usize) += 1;
        }
    }
    if seen_a.values().any(|count| *count != 1) || seen_b.values().any(|count| *count != 1) {
        return Err("aggregate contains a duplicate per-cell result".to_owned());
    }
    ensure_only_expected_cells(a_results_dir)?;
    ensure_only_expected_cells(b_results_dir)?;
    report_ab(&a, &b)
}

fn empty_side(side: Side, session_id: String) -> SideResults {
    SideResults {
        side,
        session_id,
        host: host_identity(),
        build_profile: "dev".to_owned(),
        rounds: (1..=ROUNDS)
            .map(|number| RoundResult {
                number,
                load_before: Measurement::failure("missing per-cell result", ""),
                load_after: Measurement::failure("missing per-cell result", ""),
                axes: BTreeMap::new(),
                probes: BTreeMap::new(),
                overlap_probe_output: BTreeMap::new(),
            })
            .collect(),
    }
}

fn validate_cell(results: &SideResults, side: Side, cell: Cell, size: usize) -> Result<(), String> {
    if results.side != side {
        return Err(format!(
            "{} per-cell file identifies side {}",
            cell, results.side
        ));
    }
    validate_rounds(results)?;
    for round in &results.rounds {
        if round.load_before.value.is_none() || round.load_after.value.is_none() {
            return Err(format!(
                "side {side} {cell} M={size} round {} has no load average record",
                round.number
            ));
        }
        let valid = match cell {
            Cell::Rss => {
                round.axes.is_empty() && round.probes.len() == 1 && round.probes.contains_key(&size)
            }
            Cell::Timing(axis) => {
                round.probes.is_empty()
                    && round.axes.len() == 1
                    && round
                        .axes
                        .get(&axis)
                        .is_some_and(|sizes| sizes.len() == 1 && sizes.contains_key(&size))
            }
        };
        if !valid {
            return Err(format!(
                "side {side} {cell} M={size} round {} is not one exact cell",
                round.number
            ));
        }
    }
    Ok(())
}

fn merge_cell(
    aggregate: &mut SideResults,
    cell_results: &SideResults,
    cell: Cell,
    size: usize,
) -> Result<(), String> {
    for (destination, source) in aggregate.rounds.iter_mut().zip(&cell_results.rounds) {
        if destination.load_before.value.is_some() || destination.load_after.value.is_some() {
            // Every cell has its own load envelope; keep the envelope for each cell by
            // requiring matching values only when it is the first populated entry.
        } else {
            destination.load_before = source.load_before.clone();
            destination.load_after = source.load_after.clone();
        }
        match cell {
            Cell::Rss => {
                destination
                    .probes
                    .insert(size, source.probes[&size].clone());
            }
            Cell::Timing(axis) => {
                destination
                    .axes
                    .entry(axis)
                    .or_default()
                    .insert(size, source.axes[&axis][&size].clone());
                if let Some(probe) = source
                    .overlap_probe_output
                    .get(&axis)
                    .and_then(|values| values.get(&size))
                {
                    destination
                        .overlap_probe_output
                        .entry(axis)
                        .or_default()
                        .insert(size, probe.clone());
                }
            }
        }
    }
    Ok(())
}

fn ensure_only_expected_cells(directory: &Path) -> Result<(), String> {
    let expected = OVERLAP_AXES
        .into_iter()
        .flat_map(|axis| {
            axis.sizes()
                .iter()
                .copied()
                .map(move |size| cell_filename(Cell::Timing(axis), size))
        })
        .chain(
            OVERLAP_SIZES
                .into_iter()
                .map(|size| cell_filename(Cell::Rss, size)),
        )
        .collect::<std::collections::BTreeSet<_>>();
    let observed = result_files(directory)?;
    if observed != expected {
        return Err(format!(
            "{} expected exact per-cell file set; missing={:?}, extra={:?}",
            directory.display(),
            expected.difference(&observed).collect::<Vec<_>>(),
            observed.difference(&expected).collect::<Vec<_>>()
        ));
    }
    Ok(())
}

/// The names of the JSON result files in `directory`.
#[ix_trace_rs::string_edge]
fn result_files(directory: &Path) -> Result<std::collections::BTreeSet<String>, String> {
    let mut observed = std::collections::BTreeSet::new();
    for entry in
        fs::read_dir(directory).map_err(|error| format!("read {}: {error}", directory.display()))?
    {
        let entry = entry.map_err(|error| format!("read directory entry: {error}"))?;
        if entry
            .file_type()
            .map_err(|error| format!("stat result: {error}"))?
            .is_file()
        {
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.ends_with(".json") {
                observed.insert(name);
            }
        }
    }
    Ok(observed)
}

fn recorded_artifact(target: &Path, filename: &str) -> Result<PathBuf, String> {
    let path = target.join(filename);
    let executable = fs::read_to_string(&path)
        .map_err(|error| format!("read recorded Cargo artifact {}: {error}", path.display()))?;
    let executable = PathBuf::from(executable);
    if !executable.is_file() {
        return Err(format!(
            "recorded Cargo artifact does not exist: {}",
            executable.display()
        ));
    }
    let target = target
        .canonicalize()
        .map_err(|error| format!("resolve Cargo target directory {}: {error}", target.display()))?;
    let executable = executable.canonicalize().map_err(|error| {
        format!("resolve recorded Cargo artifact {}: {error}", executable.display())
    })?;
    let profile_matches = executable.strip_prefix(&target).is_ok_and(|relative| {
        let Some(directory) = relative.parent() else {
            return false;
        };
        // Cargo can put test executables under benchmark/deps or the newer
        // <target>/benchmark/build/<package>/... layout.
        directory.ancestors().any(|profile| {
            profile.ends_with(BENCHMARK_PROFILE)
                && (1..=2).contains(&profile.components().count())
                && directory.strip_prefix(profile).is_ok_and(|subdir| {
                    subdir.as_os_str().is_empty()
                        || subdir.starts_with("deps")
                        || subdir.starts_with("build")
                })
        })
    });
    if !profile_matches {
        return Err(format!(
            "recorded Cargo artifact is outside the {BENCHMARK_PROFILE} profile directory: {}; rebuild it with the package report's build command",
            executable.display()
        ));
    }
    Ok(executable)
}

fn run_scheduled_rounds(
    a_result_path: &Path,
    b_result_path: &Path,
    a_results: &mut SideResults,
    b_results: &mut SideResults,
    run_round: &mut impl FnMut(Side, u8) -> RoundResult,
) -> Result<(), String> {
    persist_results(a_result_path, a_results)?;
    persist_results(b_result_path, b_results)?;
    for round in 1..=ROUNDS {
        a_results.rounds.push(run_round(Side::A, round));
        persist_results(a_result_path, a_results)?;
        b_results.rounds.push(run_round(Side::B, round));
        persist_results(b_result_path, b_results)?;
    }
    report_ab(a_results, b_results)
}

#[implements("NFR-160-AC-1")]
fn run_side_round(
    side: Side,
    number: u8,
    paths: &SideRoundPaths<'_>,
    selection: RoundSelection<'_>,
) -> RoundResult {
    let SideRoundPaths {
        bench,
        probe,
        criterion_home,
        result_path,
    } = *paths;
    let RoundSelection {
        axis_filters,
        sizes,
        include_replay_probes,
        candidate_timing,
    } = selection;
    let load_before = load_average()
        .map(Measurement::success)
        .unwrap_or_else(|error| Measurement::failure(error, ""));
    let mut axes = BTreeMap::new();
    for &(axis, filter) in axis_filters {
        let mut estimates = BTreeMap::new();
        let selected_sizes = if axis_filters.len() == 1 {
            sizes
        } else {
            axis.sizes()
        };
        for &size in selected_sizes {
            let baseline = format!(
                "package-{side}-round-{number}-{}-{size}",
                axis.name().replace('/', "-")
            );
            let exact_filter = if axis.criterion_label(size) != size.to_string() {
                format!("{filter}/{}", axis.criterion_label(size))
            } else if filter.ends_with(&format!("/{size}")) {
                filter.to_owned()
            } else {
                format!("{filter}/{size}")
            };
            let mut command = Command::new(bench);
            command
                .arg("--bench")
                .arg(exact_filter)
                .arg("--exact")
                .arg("--save-baseline")
                .arg(&baseline)
                .env("CRITERION_HOME", criterion_home);
            if candidate_timing {
                eprintln!("candidate round={number} timing {axis} M={size}");
                command
                    .args(["--quick", "--noplot"])
                    .env("FSL_PACKAGE_CANDIDATE_STAGES", "1");
            }
            let output = command.output();
            let result = match output {
                Ok(output) if output.status.success() => {
                    criterion_estimate(criterion_home, axis, size, &baseline)
                        .map(|estimate| Measurement {
                            output: candidate_timing
                                .then(|| String::from_utf8_lossy(&output.stdout).into_owned()),
                            ..Measurement::success(estimate)
                        })
                        .unwrap_or_else(|error| {
                            Measurement::failure(error, String::from_utf8_lossy(&output.stdout))
                        })
                }
                Ok(output) => Measurement::failure(
                    "Criterion benchmark failed",
                    format!(
                        "exit={} stderr={} stdout={}",
                        output.status,
                        String::from_utf8_lossy(&output.stderr),
                        String::from_utf8_lossy(&output.stdout)
                    ),
                ),
                Err(error) => {
                    Measurement::failure(format!("start Criterion benchmark: {error}"), "")
                }
            };
            estimates.insert(size, result);
        }
        axes.insert(axis, estimates);
    }
    let mut probes = BTreeMap::new();
    if include_replay_probes {
        for &size in sizes {
            let probe_report =
                result_path.with_extension(format!("{side}-round-{number}-m-{size}.probe"));
            let output = Command::new(probe)
                .arg("package")
                .arg("replay/request")
                .arg(size.to_string())
                .env("FSL_PACKAGE_PROBE_REPORT", &probe_report)
                .output();
            let measurement = match output {
                Ok(output) if output.status.success() => {
                    let stdout = String::from_utf8_lossy(&output.stdout);
                    parse_probe_estimate(&stdout, size)
                        .map(Measurement::success)
                        .unwrap_or_else(|error| Measurement::failure(error, stdout.to_string()))
                }
                Ok(output) => Measurement::failure(
                    format!("replay RSS probe exited {}", output.status),
                    format!(
                        "stderr={} stdout={}",
                        String::from_utf8_lossy(&output.stderr),
                        String::from_utf8_lossy(&output.stdout)
                    ),
                ),
                Err(error) => Measurement::failure(format!("start replay RSS probe: {error}"), ""),
            };
            probes.insert(size, measurement);
        }
    }
    let mut overlap_probe_output = BTreeMap::new();
    for &(axis, _) in axis_filters {
        if (candidate_timing && number != 1)
            || !matches!(
                axis,
                Axis::OverlapEmit | Axis::OverlapRead | Axis::OverlapReplay
            )
        {
            continue;
        }
        let selected_sizes = if axis_filters.len() == 1 {
            sizes
        } else {
            axis.sizes()
        };
        let probe_axis = match axis {
            Axis::OverlapEmit => "emit",
            Axis::OverlapRead => "read",
            Axis::OverlapReplay => "replay",
            _ => continue,
        };
        let mut observations = BTreeMap::new();
        for &size in selected_sizes {
            if candidate_timing {
                eprintln!("candidate round={number} owner probe {axis} M={size}");
            }
            let Some((models, sum_additions, let_bindings)) = fsl_bench::package::OVERLAP_WORKLOADS
                .into_iter()
                .find(|(models, _, _)| *models == size)
            else {
                observations.insert(
                    size,
                    Measurement::failure("overlap size has no TC-3321 tuple", ""),
                );
                continue;
            };
            let mut command = Command::new(probe);
            if candidate_timing {
                command.env("FSL_PACKAGE_CANDIDATE_STAGES", "1");
            }
            let output = command
                .arg("package")
                .arg("overlap")
                .arg(probe_axis)
                .arg(models.to_string())
                .arg(sum_additions.to_string())
                .arg(let_bindings.to_string())
                .output();
            let measurement = match output {
                Ok(output) if output.status.success() => {
                    Measurement::success(String::from_utf8_lossy(&output.stdout).into_owned())
                }
                Ok(output) => Measurement::failure(
                    format!("overlap {probe_axis} probe exited {}", output.status),
                    format!(
                        "stderr={} stdout={}",
                        String::from_utf8_lossy(&output.stderr),
                        String::from_utf8_lossy(&output.stdout)
                    ),
                ),
                Err(error) => {
                    Measurement::failure(format!("start overlap {probe_axis} probe: {error}"), "")
                }
            };
            observations.insert(size, measurement);
        }
        overlap_probe_output.insert(axis, observations);
    }
    let load_after = load_average()
        .map(Measurement::success)
        .unwrap_or_else(|error| Measurement::failure(error, ""));
    RoundResult {
        number,
        load_before,
        load_after,
        axes,
        probes,
        overlap_probe_output,
    }
}

fn build_artifact(
    target: &Path,
    cargo_args: &[&str],
    expected_name: &str,
    expected_kind: TargetKind,
) -> Result<PathBuf, String> {
    let workspace_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or_else(|| "fsl-bench manifest has no workspace parent".to_owned())?
        .to_path_buf();
    let output = Command::new("cargo")
        .args([
            "build",
            "--locked",
            "--profile",
            BENCHMARK_PROFILE,
            "-j",
            "4",
            "--message-format=json-render-diagnostics",
        ])
        .args(cargo_args)
        .current_dir(&workspace_root)
        .env("CARGO_TARGET_DIR", target)
        .output()
        .map_err(|error| format!("start Cargo artifact build for {expected_name}: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "Cargo artifact build for {expected_name} failed: stdout={} stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let mut artifact = None;
    for line in String::from_utf8_lossy(&output.stdout).lines() {
        let Ok(CargoMessage::CompilerArtifact { target, executable }) =
            serde_json::from_str::<CargoMessage>(line)
        else {
            continue;
        };
        if target.name == expected_name && target.kind.contains(&expected_kind) {
            if let Some(executable) = executable {
                artifact = Some(executable);
            }
        }
    }
    artifact.ok_or_else(|| {
        format!("Cargo JSON output contained no {expected_kind} artifact named {expected_name}")
    })
}

fn criterion_estimate(
    root: &Path,
    axis: Axis,
    size: usize,
    baseline: &str,
) -> Result<CriterionEstimate, String> {
    let path = root
        .join(axis.name().replace('/', "_"))
        .join(axis.criterion_label(size))
        .join(baseline)
        .join("estimates.json");
    let bytes = fs::read(&path).map_err(|error| format!("read {}: {error}", path.display()))?;
    let value: serde_json::Value = serde_json::from_slice(&bytes)
        .map_err(|error| format!("decode {}: {error}", path.display()))?;
    let mean = &value["mean"];
    let nanos = mean["point_estimate"]
        .as_f64()
        .ok_or_else(|| format!("{} has no mean point estimate", path.display()))?;
    let lower = mean["confidence_interval"]["lower_bound"]
        .as_f64()
        .ok_or_else(|| format!("{} has no mean CI lower bound", path.display()))?;
    let upper = mean["confidence_interval"]["upper_bound"]
        .as_f64()
        .ok_or_else(|| format!("{} has no mean CI upper bound", path.display()))?;
    Ok(CriterionEstimate {
        milliseconds: nanos / 1_000_000.0,
        ci_lower_milliseconds: lower / 1_000_000.0,
        ci_upper_milliseconds: upper / 1_000_000.0,
    })
}

fn parse_probe_estimate(output: &str, size: usize) -> Result<ProbeEstimate, String> {
    let row = ReplayProbeRow::find(output)?;
    if row.count != size || row.source_documents != 1 || !row.succeeded {
        return Err(format!(
            "probe report has wrong size or unsuccessful result: {row}"
        ));
    }
    let Some(peak_rss_kib) = row.peak_rss_kib else {
        return Err(format!("probe report has no peak RSS measurement: {row}"));
    };
    let parse_calls_per_source_document = row
        .parse_calls_per_source_document
        .ok_or_else(|| format!("probe report has no parse count: {row}"))?;
    if peak_rss_kib == 0 || parse_calls_per_source_document == 0 {
        return Err(format!(
            "probe report contains a zero RSS or parse-call value: {row}"
        ));
    }
    Ok(ProbeEstimate {
        milliseconds: row.wall_ms,
        peak_rss_kib,
        parse_calls_per_source_document,
        source_documents: row.source_documents,
    })
}

fn load_average() -> Result<LoadAverage, String> {
    let output = Command::new("uptime")
        .output()
        .map_err(|error| format!("read uptime: {error}"))?;
    if !output.status.success() {
        return Err(format!("uptime exited {}", output.status));
    }
    let text = String::from_utf8_lossy(&output.stdout);
    let values = text
        .split_once("load averages:")
        .or_else(|| text.split_once("load average:"))
        .map(|(_, tail)| tail)
        .ok_or_else(|| format!("uptime has no load average: {text}"))?
        .split(|ch: char| ch == ',' || ch.is_whitespace())
        .filter_map(|part| part.parse::<f64>().ok())
        .take(3)
        .collect::<Vec<_>>();
    let [one_minute, five_minutes, fifteen_minutes] = values.as_slice() else {
        return Err(format!("uptime has fewer than three load averages: {text}"));
    };
    Ok(LoadAverage {
        one_minute: *one_minute,
        five_minutes: *five_minutes,
        fifteen_minutes: *fifteen_minutes,
    })
}

fn persist_results(path: &Path, result: &SideResults) -> Result<(), String> {
    let bytes = serde_json::to_vec_pretty(result)
        .map_err(|error| format!("serialize {}: {error}", path.display()))?;
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|error| format!("create {}: {error}", parent.display()))?;
    }
    let temporary = path.with_extension("json.tmp");
    fs::write(&temporary, bytes)
        .map_err(|error| format!("write {}: {error}", temporary.display()))?;
    fs::rename(&temporary, path).map_err(|error| {
        format!(
            "rename {} to {}: {error}",
            temporary.display(),
            path.display()
        )
    })
}

fn reserve_results(path: &Path, result: &SideResults) -> Result<(), String> {
    let bytes = serde_json::to_vec_pretty(result)
        .map_err(|error| format!("serialize {}: {error}", path.display()))?;
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|error| format!("create {}: {error}", parent.display()))?;
    }
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|error| format!("reserve new results file {}: {error}", path.display()))?;
    file.write_all(&bytes)
        .map_err(|error| format!("write {}: {error}", path.display()))?;
    file.sync_all()
        .map_err(|error| format!("sync {}: {error}", path.display()))
}

fn report_ab_files(a_path: &Path, b_path: &Path) -> Result<(), String> {
    let a: SideResults = read_results(a_path)?;
    let b: SideResults = read_results(b_path)?;
    report_ab(&a, &b)
}

fn read_results(path: &Path) -> Result<SideResults, String> {
    let bytes = fs::read(path).map_err(|error| format!("read {}: {error}", path.display()))?;
    serde_json::from_slice(&bytes).map_err(|error| format!("decode {}: {error}", path.display()))
}

#[implements("NFR-160-AC-1")]
fn report_ab(a: &SideResults, b: &SideResults) -> Result<(), String> {
    if a.side != Side::A || b.side != Side::B {
        return Err("A/B result files must identify sides A and B".to_owned());
    }
    if a.session_id != b.session_id {
        return Err("A/B result files belong to different sessions".to_owned());
    }
    if a.host != b.host || a.build_profile != b.build_profile {
        return Err(format!(
            "A/B matched report requires one host and build profile: A={}/{} B={}/{}",
            a.host, a.build_profile, b.host, b.build_profile
        ));
    }
    validate_rounds(a)?;
    validate_rounds(b)?;
    let mut failures = Vec::new();
    println!("round load averages before/after (A and B; 1/5/15 minutes)");
    for index in 0..usize::from(ROUNDS) {
        let ar = &a.rounds[index];
        let br = &b.rounds[index];
        println!(
            "round={} A={:?}->{:?} B={:?}->{:?}",
            ar.number,
            ar.load_before.value,
            ar.load_after.value,
            br.load_before.value,
            br.load_after.value
        );
        for (side, measurement) in [
            ("A before", &ar.load_before),
            ("A after", &ar.load_after),
            ("B before", &br.load_before),
            ("B after", &br.load_after),
        ] {
            if let Some(error) = &measurement.error {
                failures.push(format!("round {} load {side}: {error}", ar.number));
            }
        }
    }
    for axis in OVERLAP_AXES {
        for &size in axis.sizes() {
            let a_values = metric_values(a, axis, size, &mut failures);
            let b_values = metric_values(b, axis, size, &mut failures);
            if let (Some(a_values), Some(b_values)) = (a_values, b_values) {
                let a_ms = a_values
                    .iter()
                    .map(|estimate| estimate.milliseconds)
                    .collect::<Vec<_>>();
                let b_ms = b_values
                    .iter()
                    .map(|estimate| estimate.milliseconds)
                    .collect::<Vec<_>>();
                print_round_values(axis, size, &a_ms, &b_ms);
                if matches!(
                    axis,
                    Axis::OverlapEmit | Axis::OverlapRead | Axis::OverlapReplay
                ) {
                    if !print_overlap_evidence(axis, size, a, b, &a_ms, &b_ms) {
                        failures.push(format!(
                            "{axis} M={size} has a failed probe or exceeds heap/RSS session noise"
                        ));
                    }
                }
                let noise = session_noise(&a_ms, &b_ms, |round| {
                    let ai = &a_values[round];
                    let bi = &b_values[round];
                    max_ci_ratio(ai).max(max_ci_ratio(bi))
                });
                let a_median = median(&a_ms);
                let b_median = median(&b_ms);
                let decision = within_noise(a_median, b_median, noise);
                println!(
                    "{}",
                    metric_summary_line(axis, size, a_median, b_median, noise)
                );
                if !decision {
                    failures.push(format!(
                        "{axis} M={size} exceeds A median plus session noise"
                    ));
                }
            }
        }
        if axis.has_scaling_exponent() {
            report_exponents(a, b, axis, &mut failures);
        }
    }
    for size in OVERLAP_SIZES {
        let a_values = probe_values(a, size, &mut failures);
        let b_values = probe_values(b, size, &mut failures);
        if let (Some(a_values), Some(b_values)) = (a_values, b_values) {
            for round in 0..usize::from(ROUNDS) {
                println!(
                    "replay/request peak-rss M={size} round={} A_kib={} B_kib={}",
                    round + 1,
                    a_values[round].peak_rss_kib,
                    b_values[round].peak_rss_kib
                );
            }
            let a_rss = a_values
                .iter()
                .map(|probe| probe.peak_rss_kib as f64)
                .collect::<Vec<_>>();
            let b_rss = b_values
                .iter()
                .map(|probe| probe.peak_rss_kib as f64)
                .collect::<Vec<_>>();
            let a_median = median(&a_rss);
            let b_median = median(&b_rss);
            let noise = mad(&a_rss) / a_median.max(f64::MIN_POSITIVE);
            let noise = noise.max(mad(&b_rss) / b_median.max(f64::MIN_POSITIVE));
            let decision = within_noise(a_median, b_median, noise);
            println!("{}", rss_summary_line(a_median, b_median, noise));
            if !decision {
                failures.push(format!(
                    "replay/request M={size} exceeds A peak RSS plus session noise"
                ));
            }
            for (round, (a_probe, b_probe)) in a_values.iter().zip(&b_values).enumerate() {
                if b_probe.parse_calls_per_source_document > a_probe.parse_calls_per_source_document
                {
                    failures.push(format!(
                        "AC-5 replay/request M={size} round={} B parse calls exceed A",
                        round + 1
                    ));
                }
            }
            println!(
                "AC-5 replay/request M={size} parse_calls_per_source_document A={:?} B={:?}",
                a_values
                    .iter()
                    .map(|probe| probe.parse_calls_per_source_document)
                    .collect::<Vec<_>>(),
                b_values
                    .iter()
                    .map(|probe| probe.parse_calls_per_source_document)
                    .collect::<Vec<_>>()
            );
        }
    }
    if !failures.is_empty() {
        for failure in &failures {
            eprintln!("A/B evidence invalid or failed: {failure}");
        }
        return Err(format!(
            "{} A/B evidence failures; no result was replaced: {}",
            failures.len(),
            failures.join("; ")
        ));
    }
    Ok(())
}

fn validate_rounds(results: &SideResults) -> Result<(), String> {
    if results.rounds.len() != usize::from(ROUNDS) {
        return Err(format!(
            "side {} has {} rounds, expected {ROUNDS}",
            results.side,
            results.rounds.len()
        ));
    }
    for (index, round) in results.rounds.iter().enumerate() {
        if round.number != u8::try_from(index + 1).unwrap_or(u8::MAX) {
            return Err(format!(
                "side {} has duplicate or unordered rounds",
                results.side
            ));
        }
    }
    Ok(())
}

fn metric_values<'a>(
    side: &'a SideResults,
    axis: Axis,
    size: usize,
    failures: &mut Vec<String>,
) -> Option<Vec<&'a CriterionEstimate>> {
    let mut values = Vec::new();
    for round in &side.rounds {
        match round.axes.get(&axis).and_then(|sizes| sizes.get(&size)) {
            Some(Measurement {
                value: Some(value),
                error: None,
                ..
            }) => values.push(value),
            Some(Measurement {
                error: Some(error),
                output,
                ..
            }) => {
                failures.push(format!(
                    "side {} {axis} M={size} round {}: {error}; output={output:?}",
                    side.side, round.number
                ));
            }
            _ => failures.push(format!(
                "side {} missing {axis} M={size} round {}",
                side.side, round.number
            )),
        }
    }
    (values.len() == usize::from(ROUNDS)).then_some(values)
}

fn probe_values<'a>(
    side: &'a SideResults,
    size: usize,
    failures: &mut Vec<String>,
) -> Option<Vec<&'a ProbeEstimate>> {
    let mut values = Vec::new();
    for round in &side.rounds {
        match round.probes.get(&size) {
            Some(Measurement {
                value: Some(value),
                error: None,
                ..
            }) => values.push(value),
            Some(Measurement {
                error: Some(error),
                output,
                ..
            }) => {
                failures.push(format!(
                    "side {} replay/request RSS M={size} round {}: {error}; output={output:?}",
                    side.side, round.number
                ));
            }
            _ => failures.push(format!(
                "side {} missing replay/request RSS M={size} round {}",
                side.side, round.number
            )),
        }
    }
    (values.len() == usize::from(ROUNDS)).then_some(values)
}

fn print_round_values(axis: Axis, size: usize, a: &[f64], b: &[f64]) {
    for round in 0..usize::from(ROUNDS) {
        println!(
            "{axis} M={size} round={} A={:.6} B={:.6} unit={}",
            round + 1,
            a[round],
            b[round],
            axis.unit()
        );
    }
}

fn print_overlap_evidence(
    axis: Axis,
    size: usize,
    a: &SideResults,
    b: &SideResults,
    a_ms: &[f64],
    b_ms: &[f64],
) -> bool {
    let Some((models, sum_additions, let_bindings)) = fsl_bench::package::OVERLAP_WORKLOADS
        .into_iter()
        .find(|(models, _, _)| *models == size)
    else {
        return false;
    };
    let mut paired_probe_success = true;
    for round in 0..usize::from(ROUNDS) {
        for (side, results, value) in [(Side::A, a, a_ms[round]), (Side::B, b, b_ms[round])] {
            println!(
                "overlap-evidence phase={axis} models={models} sum_additions={sum_additions} let_bindings={let_bindings} fixture=TC-3321/{models}-{sum_additions}-{let_bindings} control_fixture={} side={side} pair_round={} profile={} host={} limits=emit-output-2^32,read-artifact-2^30+storage-2^30+nodes-2^20+edges-2^22+occurrences-2^22,replay-input-2^30 wall_ms={value:.6}",
                if matches!(axis, Axis::OverlapReplay) { "ObservedTemporal-control" } else { "none" },
                results.rounds[round].number,
                results.build_profile,
                results.host
            );
            match results.rounds[round]
                .overlap_probe_output
                .get(&axis)
                .and_then(|sizes| sizes.get(&size))
            {
                Some(measurement) if measurement.value.is_some() => println!(
                    "overlap-phase-observation phase={axis} models={models} sum_additions={sum_additions} let_bindings={let_bindings} side={side} pair_round={} profile={} host={} output={}",
                    results.rounds[round].number,
                    results.build_profile,
                    results.host,
                    measurement.value.as_deref().unwrap_or_default().trim()
                ),
                Some(measurement) => println!(
                    "overlap-phase-observation phase={axis} models={models} side={side} pair_round={} failed={} output={}",
                    results.rounds[round].number,
                    measurement.error.as_deref().unwrap_or("probe output unavailable"),
                    measurement.output.as_deref().unwrap_or_default().trim()
                ),
                None => println!(
                    "overlap-phase-observation phase={axis} models={models} side={side} pair_round={} failed=probe-not-recorded",
                    results.rounds[round].number
                ),
            }
            paired_probe_success &= results.rounds[round]
                .overlap_probe_output
                .get(&axis)
                .and_then(|sizes| sizes.get(&size))
                .and_then(|measurement| measurement.value.as_deref())
                .is_some_and(|output| output.contains("succeeded=true"));
        }
    }
    let mut memory_metrics = vec!["phase_peak_bytes", "peak_rss_kib"];
    if matches!(axis, Axis::OverlapReplay) {
        memory_metrics.push("temporal_phase_peak_bytes");
    }
    for metric in memory_metrics {
        let (Some(a_values), Some(b_values)) = (
            overlap_probe_values(a, axis, size, metric),
            overlap_probe_values(b, axis, size, metric),
        ) else {
            println!("overlap-memory phase={axis} models={models} metric={metric} missing=paired-observation");
            paired_probe_success = false;
            continue;
        };
        let a_median = median(&a_values);
        let b_median = median(&b_values);
        let noise = (mad(&a_values) / a_median.max(f64::MIN_POSITIVE))
            .max(mad(&b_values) / b_median.max(f64::MIN_POSITIVE));
        let pass = within_noise(a_median, b_median, noise);
        println!(
            "overlap-memory phase={axis} models={models} sum_additions={sum_additions} let_bindings={let_bindings} metric={metric} A_median={a_median:.0} B_median={b_median:.0} noise={:.2}% {}",
            noise * 100.0,
            if pass { "pass" } else { "fail" }
        );
        paired_probe_success &= pass;
    }
    paired_probe_success
}

fn overlap_probe_values(
    side: &SideResults,
    axis: Axis,
    size: usize,
    metric: &str,
) -> Option<Vec<f64>> {
    let values = side
        .rounds
        .iter()
        .map(|round| {
            let output = round
                .overlap_probe_output
                .get(&axis)?
                .get(&size)?
                .value
                .as_deref()?;
            if !output.contains("succeeded=true") {
                return None;
            }
            output
                .split_whitespace()
                .filter_map(|token| token.split_once('='))
                .find(|(name, _)| *name == metric)?
                .1
                .parse::<f64>()
                .ok()
        })
        .collect::<Option<Vec<_>>>()?;
    (values.len() == usize::from(ROUNDS)).then_some(values)
}

fn host_identity() -> String {
    std::env::var("HOSTNAME")
        .ok()
        .filter(|host| !host.is_empty())
        .or_else(|| {
            Command::new("hostname")
                .output()
                .ok()
                .filter(|output| output.status.success())
                .map(|output| String::from_utf8_lossy(&output.stdout).trim().to_owned())
                .filter(|host| !host.is_empty())
        })
        .unwrap_or_else(|| "host-unavailable".to_owned())
}

fn metric_summary_line(
    axis: Axis,
    size: usize,
    a_median: f64,
    b_median: f64,
    noise: f64,
) -> String {
    let decision = within_noise(a_median, b_median, noise);
    format!(
        "{axis} M={size} A_median={a_median:.6} B_median={b_median:.6} unit={} noise={:.2}% {}",
        axis.unit(),
        noise * 100.0,
        if decision { "pass" } else { "fail" }
    )
}

fn within_noise(a_median: f64, b_median: f64, noise: f64) -> bool {
    b_median <= a_median * (1.0 + noise)
}

fn rss_summary_line(a_median_kib: f64, b_median_kib: f64, noise: f64) -> String {
    format!(
        "replay/request peak-rss A_median_kib={a_median_kib:.0} B_median_kib={b_median_kib:.0} noise={:.2}% {}",
        noise * 100.0,
        if within_noise(a_median_kib, b_median_kib, noise) {
            "pass"
        } else {
            "fail"
        }
    )
}

fn report_exponents(a: &SideResults, b: &SideResults, axis: Axis, failures: &mut Vec<String>) {
    let mut a_exponents = Vec::new();
    let mut b_exponents = Vec::new();
    for round_index in 0..usize::from(ROUNDS) {
        let get = |side: &SideResults, size: usize| {
            side.rounds[round_index]
                .axes
                .get(&axis)
                .and_then(|sizes| sizes.get(&size))
                .and_then(|measurement| measurement.value.as_ref())
                .map(|estimate| estimate.milliseconds)
        };
        match (
            get(a, 1),
            get(a, 10),
            get(a, 100),
            get(b, 1),
            get(b, 10),
            get(b, 100),
        ) {
            (
                Some(a_one),
                Some(a_ten),
                Some(a_hundred),
                Some(b_one),
                Some(b_ten),
                Some(b_hundred),
            ) if [a_one, a_ten, a_hundred, b_one, b_ten, b_hundred]
                .into_iter()
                .all(|estimate| estimate > 0.0) =>
            {
                let a_exp = scaling_exponent([a_one, a_ten, a_hundred]);
                let b_exp = scaling_exponent([b_one, b_ten, b_hundred]);
                a_exponents.push(a_exp);
                b_exponents.push(b_exp);
                println!(
                    "{axis} scaling exponent M=1->10->100 round={} A={a_exp:.6} B={b_exp:.6}",
                    round_index + 1
                );
            }
            _ => failures.push(format!(
                "cannot compute {axis} scaling exponent for round {}",
                round_index + 1
            )),
        }
    }
    if a_exponents.len() == usize::from(ROUNDS) && b_exponents.len() == usize::from(ROUNDS) {
        println!(
            "{}",
            exponent_summary_line(axis, median(&a_exponents), median(&b_exponents))
        );
    }
}

fn exponent_summary_line(axis: Axis, a_exponent: f64, b_exponent: f64) -> String {
    format!("{axis} scaling exponent median M=1->10->100 A={a_exponent:.6} B={b_exponent:.6}")
}

fn scaling_exponent(estimates_ms: [f64; 3]) -> f64 {
    let sizes = [1.0_f64, 10.0, 100.0];
    let log_sizes = sizes.map(f64::ln);
    let log_estimates = estimates_ms.map(f64::ln);
    let mean_log_size = log_sizes.iter().sum::<f64>() / 3.0;
    let mean_log_estimate = log_estimates.iter().sum::<f64>() / 3.0;
    let covariance = log_sizes
        .iter()
        .zip(log_estimates.iter())
        .map(|(size, estimate)| (size - mean_log_size) * (estimate - mean_log_estimate))
        .sum::<f64>();
    let variance = log_sizes
        .iter()
        .map(|size| (size - mean_log_size).powi(2))
        .sum::<f64>();
    covariance / variance
}

fn median(values: &[f64]) -> f64 {
    let mut sorted = values.to_vec();
    sorted.sort_by(f64::total_cmp);
    let middle = sorted.len() / 2;
    if sorted.len().is_multiple_of(2) {
        (sorted[middle - 1] + sorted[middle]) / 2.0
    } else {
        sorted[middle]
    }
}

fn mad(values: &[f64]) -> f64 {
    let middle = median(values);
    let deviations = values
        .iter()
        .map(|value| (value - middle).abs())
        .collect::<Vec<_>>();
    median(&deviations)
}

fn max_ci_ratio(estimate: &CriterionEstimate) -> f64 {
    let half_width = (estimate.ci_upper_milliseconds - estimate.ci_lower_milliseconds).abs() / 2.0;
    half_width / estimate.milliseconds.max(f64::MIN_POSITIVE)
}

fn session_noise(a: &[f64], b: &[f64], ci_ratio: impl Fn(usize) -> f64) -> f64 {
    let a_median = median(a).max(f64::MIN_POSITIVE);
    let b_median = median(b).max(f64::MIN_POSITIVE);
    let ci = (0..a.len()).map(ci_ratio).fold(0.0, f64::max);
    (mad(a) / a_median).max(mad(b) / b_median).max(ci)
}

fn report_single(target: &Path, only_axis: Option<Axis>) -> Result<(), Box<dyn Error>> {
    let marker = fs::read_to_string(target.join(MARKER))?.parse::<u128>()?;
    println!("NFR-141 live Criterion estimates");
    println!("axis M unit estimate");
    let mut missing = Vec::new();
    for axis in AXES {
        if only_axis.is_some_and(|selected| selected != axis) {
            continue;
        }
        let mut rows = Vec::new();
        for &size in axis.sizes() {
            let Some(nanos) = single_estimate(target, axis, size, marker)? else {
                missing.push(format!("{axis}/{size}"));
                continue;
            };
            let millis = nanos / 1_000_000.0;
            println!("{axis} {size} {} {millis:.6}", axis.unit());
            rows.push((size, millis));
        }
        if rows.len() == axis.sizes().len() && axis.has_scaling_exponent() {
            let first = rows[0];
            let last = rows[rows.len() - 1];
            let exponent = (last.1 / first.1).ln() / (last.0 as f64 / first.0 as f64).ln();
            println!("{axis} exponent {}->{} {exponent:.6}", first.0, last.0);
        }
    }
    for size in SIZES {
        let path = target
            .join("package-probe-report")
            .join(format!("replay-{size}"));
        match fs::read_to_string(path) {
            Ok(row) if parse_probe_estimate(&row, size).is_ok() => {
                println!("replay/request isolated {row}")
            }
            _ => missing.push(format!("replay/request probe M={size}")),
        }
    }
    if !missing.is_empty() {
        return Err(io::Error::other(format!(
            "incomplete NFR-141 report; missing fresh rows: {missing:?}"
        ))
        .into());
    }
    Ok(())
}

fn single_estimate(
    target: &Path,
    axis: Axis,
    size: usize,
    marker: u128,
) -> Result<Option<f64>, Box<dyn Error>> {
    let path = target
        .join("criterion")
        .join(axis.name().replace('/', "_"))
        .join(axis.criterion_label(size))
        .join("new/estimates.json");
    let Ok(metadata) = fs::metadata(&path) else {
        return Ok(None);
    };
    if metadata
        .modified()?
        .duration_since(std::time::UNIX_EPOCH)?
        .as_nanos()
        <= marker
    {
        return Ok(None);
    }
    let estimates: serde_json::Value = serde_json::from_slice(&fs::read(path)?)?;
    estimates["mean"]["point_estimate"]
        .as_f64()
        .map(Some)
        .ok_or_else(|| io::Error::other("Criterion estimate has no mean point estimate").into())
}

#[cfg(test)]
fn complete_probe_report(report: &str) -> bool {
    parse_probe_estimate(report, 1).is_ok()
}

#[cfg(test)]
mod tests {
    use super::{
        complete_probe_report, exponent_summary_line, median, metric_summary_line,
        recorded_artifact, report_ab_files,
        scaling_exponent, session_noise, Axis, Cell, CriterionEstimate, LoadAverage, Measurement,
        ProbeEstimate, RoundResult, Side, SideResults, TargetKind, AXES, OVERLAP_AXES,
        BENCHMARK_PROFILE, OVERLAP_SIZES, ROUNDS,
    };
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;
    use std::path::{Path, PathBuf};

    #[trace("NFR-160-AC-1")]
    #[test]
    fn package_report_rejects_a_marker_for_the_old_profile() {
        let target = tempfile::tempdir().unwrap();
        let marker = target.path().join("package-bench-executable");
        for (profile, accepted) in [("release", false), (BENCHMARK_PROFILE, true)] {
            let directories = [
                target.path().join(profile).join("deps"),
                target
                    .path()
                    .join("x86_64-unknown-linux-gnu")
                    .join(profile)
                    .join("build/fsl-bench-example/deps"),
            ];
            for deps in directories {
                std::fs::create_dir_all(&deps).unwrap();
                let executable = deps.join("package-bench");
                std::fs::write(&executable, b"artifact").unwrap();
                std::fs::write(&marker, executable.to_str().unwrap()).unwrap();
                assert_eq!(
                    recorded_artifact(target.path(), "package-bench-executable").is_ok(),
                    accepted,
                );
            }
        }
    }

    #[test]
    fn overlap_axes_match_both_tc3321_endpoint_workloads() {
        assert_eq!(
            [Axis::OverlapEmit, Axis::OverlapRead, Axis::OverlapReplay].map(Axis::name),
            [
                "package/overlap/emit",
                "package/overlap/read",
                "package/overlap/replay",
            ]
        );
        assert_eq!(OVERLAP_SIZES, [10, 500]);
        assert_eq!(
            OVERLAP_SIZES.map(|size| Axis::OverlapRead.criterion_label(size)),
            ["10-sum2500-let2500", "500-sum10000-let5000",]
        );
    }

    #[trace("NFR-160-AC-1", "NFR-160-AC-4")]
    #[test]
    fn candidate_report_requires_all_endpoint_phase_observations() {
        let mut side = synthetic_side(Side::B, 1.0);
        for round in &mut side.rounds[1..] {
            round.overlap_probe_output.clear();
        }
        let replay_probe = side.rounds[0]
            .overlap_probe_output
            .get_mut(&Axis::OverlapReplay)
            .unwrap()
            .get_mut(&500)
            .unwrap();
        let output = replay_probe.value.as_mut().unwrap();
        *output = output.replacen("phase_live_bytes=", "phase_live_bytes=-", 1);
        let candidate = super::CandidateResults {
            session_id: "candidate-session".to_owned(),
            host: "fixture-host".to_owned(),
            build_profile: BENCHMARK_PROFILE.to_owned(),
            rounds: side.rounds,
        };
        super::report_candidate(&candidate)
            .expect("three timings and one owner observation cover each endpoint phase");

        let mut mismatched = candidate.clone();
        let replay_probe = mismatched.rounds[0]
            .overlap_probe_output
            .get_mut(&Axis::OverlapReplay)
            .unwrap()
            .get_mut(&500)
            .unwrap();
        let output = replay_probe.value.as_mut().unwrap();
        *output = output.replacen("M=500", "M=10", 1);
        assert!(super::report_candidate(&mismatched)
            .expect_err("a mislabelled observation is rejected")
            .contains("M=500 phase observation"));

        let mut missing_stage = candidate.clone();
        let read = missing_stage.rounds[1]
            .axes
            .get_mut(&Axis::OverlapRead)
            .unwrap()
            .get_mut(&10)
            .unwrap();
        read.output = None;
        assert!(super::report_candidate(&missing_stage)
            .expect_err("a phase timing must be present in all three rounds")
            .contains("missing evaluation-view M=10 candidate timing"));

        let mut incomplete = candidate;
        incomplete.rounds.pop();
        assert!(super::report_candidate(&incomplete)
            .expect_err("incomplete candidate results are rejected")
            .contains("expected 3"));
    }

    #[trace("NFR-160-AC-1")]
    #[test]
    fn isolated_replay_probe_report_requires_numeric_peak_rss() {
        let measured = "axis=replay/request M=1 wall_ms=12.500 peak_rss_kib=32768 parse_calls_per_source_document=1 source_documents=1 succeeded=true";
        assert!(complete_probe_report(measured));
        let no_counter = measured.replace(
            "parse_calls_per_source_document=1",
            "parse_calls_per_source_document=unavailable",
        );
        assert!(!complete_probe_report(&no_counter));
        let unavailable = "axis=replay/request M=1 wall_ms=12.500 peak_rss_kib=unavailable parse_calls_per_source_document=1 source_documents=1 succeeded=true";
        assert!(!complete_probe_report(unavailable));
    }

    #[trace("NFR-160-AC-1")]
    #[test]
    fn report_uses_three_round_median_and_full_m_range_exponent() {
        let estimates = [10.0, 20.0, 100.0];
        assert_eq!(median(&estimates), 20.0);
        assert!((scaling_exponent([1.0, 10.0, 100.0]) - 1.0).abs() < 1e-12);
        assert!((scaling_exponent([1.0, 100.0, 10_000.0]) - 2.0).abs() < 1e-12);
        assert!((scaling_exponent([1.0, 10.0, 10_000.0]) - 2.0).abs() < 1e-12);

        let a_times = [98.0, 100.0, 102.0];
        let b_times = [97.0, 99.0, 101.0];
        let a_ci = CriterionEstimate {
            milliseconds: 100.0,
            ci_lower_milliseconds: 98.0,
            ci_upper_milliseconds: 102.0,
        };
        let b_ci = CriterionEstimate {
            milliseconds: 99.0,
            ci_lower_milliseconds: 97.02,
            ci_upper_milliseconds: 100.98,
        };
        let noise = session_noise(&a_times, &b_times, |_| {
            super::max_ci_ratio(&a_ci).max(super::max_ci_ratio(&b_ci))
        });
        assert!((noise - 0.02).abs() < 1e-12, "CI width determines noise");
        assert!(!super::within_noise(100.0, 103.0, noise));
        assert!(!super::within_noise(50_000.0, 51_500.0, noise));
        assert!(metric_summary_line(Axis::PackageEmit, 1, 100.0, 103.0, noise).ends_with("fail"));
        assert!(super::rss_summary_line(50_000.0, 51_500.0, noise).ends_with("fail"));
    }

    #[trace("NFR-160-AC-1")]
    #[test]
    fn run_side_round_selects_and_reads_an_overlap_cell() {
        let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let workspace_root = manifest_dir.parent().expect("FSL workspace root");
        let target_dir = std::env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| workspace_root.join("target"));
        let bench = super::build_artifact(
            &target_dir,
            &["-p", "fsl-bench", "--bench", "package"],
            "package",
            TargetKind::Bench,
        )
        .expect("Cargo JSON output identifies the package Criterion executable");
        let probe = super::build_artifact(
            &target_dir,
            &["-p", "fsl-bench", "--bin", "fsl-bench-probe"],
            "fsl-bench-probe",
            TargetKind::Bin,
        )
        .expect("Cargo JSON output identifies the overlap probe executable");
        let (root, result_path, _) = result_paths();
        let criterion_home = root.join("criterion");
        std::fs::create_dir_all(&criterion_home).expect("Criterion result directory creates");
        let round = super::run_side_round(
            Side::A,
            1,
            &super::SideRoundPaths {
                bench: &bench,
                probe: &probe,
                criterion_home: &criterion_home,
                result_path: &result_path,
            },
            super::RoundSelection {
                axis_filters: &[(Axis::OverlapEmit, "package/overlap/emit")],
                sizes: &OVERLAP_SIZES,
                include_replay_probes: false,
                candidate_timing: false,
            },
        );
        for size in OVERLAP_SIZES {
            let estimate = round.axes[&Axis::OverlapEmit][&size]
                .value
                .as_ref()
                .expect("each endpoint overlap --bench run writes a Criterion estimate");
            assert!(estimate.milliseconds > 0.0);
            assert!(estimate.ci_upper_milliseconds >= estimate.ci_lower_milliseconds);
        }
        assert!(round.probes.is_empty());
        for size in OVERLAP_SIZES {
            assert!(
                round.overlap_probe_output[&Axis::OverlapEmit][&size]
                    .value
                    .as_ref()
                    .is_some_and(|output| output.contains("succeeded=true")),
                "M={size} overlap parity probe succeeds"
            );
            let selected = criterion_home
                .join("package_overlap_emit")
                .join(Axis::OverlapEmit.criterion_label(size))
                .join(format!("package-A-round-1-package-overlap-emit-{size}"))
                .join("estimates.json");
            assert!(
                selected.exists(),
                "the M={size} overlap filter wrote its estimate"
            );
        }
        std::fs::remove_dir_all(root).expect("temporary Criterion artifacts are removed");
    }

    #[trace("NFR-160-AC-1")]
    #[test]
    fn report_ab_reads_complete_three_round_endpoint_matrices_and_summarizes_them() {
        let (root, a_path, b_path) = result_paths();
        let a = synthetic_side(Side::A, 1.0);
        let b = synthetic_side(Side::B, 0.99);
        super::persist_results(&a_path, &a).expect("A result file writes");
        super::persist_results(&b_path, &b).expect("B result file writes");

        assert_eq!(a.rounds.len(), usize::from(ROUNDS));
        assert_eq!(b.rounds.len(), usize::from(ROUNDS));
        for round in a.rounds.iter().chain(&b.rounds) {
            assert!(round.load_before.value.is_some());
            assert!(round.load_after.value.is_some());
            assert_eq!(round.axes.len(), AXES.len());
            for axis in AXES {
                assert_eq!(round.axes[&axis].len(), axis.sizes().len());
            }
            assert_eq!(round.probes.len(), OVERLAP_SIZES.len());
        }
        report_ab_files(&a_path, &b_path).expect("complete A/B results report successfully");

        let a_emit_m10 = a
            .rounds
            .iter()
            .map(|round| {
                round.axes[&Axis::OverlapEmit][&10]
                    .value
                    .as_ref()
                    .unwrap()
                    .milliseconds
            })
            .collect::<Vec<_>>();
        let b_emit_m10 = b
            .rounds
            .iter()
            .map(|round| {
                round.axes[&Axis::OverlapEmit][&10]
                    .value
                    .as_ref()
                    .unwrap()
                    .milliseconds
            })
            .collect::<Vec<_>>();
        let a_estimates = a
            .rounds
            .iter()
            .map(|round| round.axes[&Axis::OverlapEmit][&10].value.as_ref().unwrap())
            .collect::<Vec<_>>();
        let b_estimates = b
            .rounds
            .iter()
            .map(|round| round.axes[&Axis::OverlapEmit][&10].value.as_ref().unwrap())
            .collect::<Vec<_>>();
        let expected_noise = session_noise(&a_emit_m10, &b_emit_m10, |index| {
            super::max_ci_ratio(a_estimates[index]).max(super::max_ci_ratio(b_estimates[index]))
        });
        assert_eq!(median(&a_emit_m10), 10.89);
        assert_eq!(median(&b_emit_m10), 10.7811);
        assert_eq!(
            metric_summary_line(
                Axis::OverlapEmit,
                10,
                median(&a_emit_m10),
                median(&b_emit_m10),
                expected_noise,
            ),
            format!(
                "package/overlap/emit M=10 A_median=10.890000 B_median=10.781100 unit=ms/package noise={:.2}% pass",
                expected_noise * 100.0
            )
        );
        assert_eq!(
            scaling_exponent([3.0, 30.0, 300.0]),
            1.0,
            "the 1→10→100 workload has linear scaling"
        );
        assert_eq!(
            exponent_summary_line(Axis::PackageEmit, 1.0, 1.0),
            "package/emit scaling exponent median M=1->10->100 A=1.000000 B=1.000000"
        );

        let loaded_round: RoundResult = super::read_results(&a_path).unwrap().rounds[2].clone();
        assert_eq!(loaded_round.number, 3);
        assert_eq!(
            loaded_round.load_before.value.as_ref().unwrap().one_minute,
            3.0
        );
        assert_eq!(
            loaded_round.load_after.value.as_ref().unwrap().one_minute,
            3.5
        );
        std::fs::remove_dir_all(root).expect("temporary A/B results are removed");
    }

    #[trace("NFR-160-AC-1")]
    #[test]
    fn resume_b_appends_only_round_three_and_refuses_invalid_prefixes() {
        let (root, a_path, b_path) = result_paths();
        let a = synthetic_side(Side::A, 1.0);
        let b = synthetic_side(Side::B, 0.99);
        let mut b_prefix = b.clone();
        b_prefix.rounds.pop();
        super::persist_results(&a_path, &a).expect("A result writes");
        super::persist_results(&b_path, &b_prefix).expect("partial B result writes");
        let a_before = std::fs::read(&a_path).expect("A bytes read");
        let b_first_two = b_prefix.rounds.clone();
        let final_round = b.rounds[usize::from(super::ROUNDS - 1)].clone();
        let mut calls = Vec::new();

        super::resume_b_round(&a_path, &b_path, "test-session", |side, number| {
            calls.push((side, number));
            final_round.clone()
        })
        .expect("the missing B round resumes");

        assert_eq!(calls, vec![(Side::B, super::ROUNDS)]);
        assert_eq!(std::fs::read(&a_path).unwrap(), a_before);
        let resumed = super::read_results(&b_path).expect("completed B result reads");
        assert_eq!(
            serde_json::to_value(&resumed.rounds[..2]).unwrap(),
            serde_json::to_value(&b_first_two).unwrap()
        );
        assert_eq!(resumed.rounds[2].number, super::ROUNDS);

        let invalid = [
            ("wrong A side", 0),
            ("wrong B side", 1),
            ("different session ids", 2),
            ("stale active marker", 3),
            ("missing A round", 4),
            ("extra A round", 5),
            ("unordered A rounds", 6),
            ("missing B round", 7),
            ("extra B round", 8),
            ("unordered B rounds", 9),
            ("malformed A JSON", 10),
            ("malformed B JSON", 11),
        ];
        for (label, shape) in invalid {
            let case = root.join(format!("invalid-{shape}"));
            std::fs::create_dir_all(&case).unwrap();
            let a_path = case.join("a.json");
            let b_path = case.join("b.json");
            let mut a_case = a.clone();
            let mut b_case = b_prefix.clone();
            match shape {
                0 => a_case.side = Side::B,
                1 => b_case.side = Side::A,
                2 => b_case.session_id = "other-session".to_owned(),
                4 => {
                    a_case.rounds.pop();
                }
                5 => a_case
                    .rounds
                    .push(a_case.rounds[usize::from(super::ROUNDS - 1)].clone()),
                6 => a_case.rounds.swap(0, 1),
                7 => {
                    b_case.rounds.pop();
                }
                8 => b_case
                    .rounds
                    .push(b.rounds[usize::from(super::ROUNDS - 1)].clone()),
                9 => b_case.rounds.swap(0, 1),
                _ => {}
            }
            super::persist_results(&a_path, &a_case).unwrap();
            super::persist_results(&b_path, &b_case).unwrap();
            if shape == 10 {
                std::fs::write(&a_path, b"{").unwrap();
            }
            if shape == 11 {
                std::fs::write(&b_path, b"{").unwrap();
            }
            let a_before = std::fs::read(&a_path).unwrap();
            let b_before = std::fs::read(&b_path).unwrap();
            let mut calls = Vec::new();
            let active = if shape == 3 {
                "stale-session"
            } else {
                "test-session"
            };
            let error = super::resume_b_round(&a_path, &b_path, active, |side, number| {
                calls.push((side, number));
                final_round.clone()
            })
            .expect_err(label);
            assert!(!error.is_empty(), "{label}");
            assert!(calls.is_empty(), "{label} invoked the runner");
            assert_eq!(
                std::fs::read(&a_path).unwrap(),
                a_before,
                "{label} changed A"
            );
            assert_eq!(
                std::fs::read(&b_path).unwrap(),
                b_before,
                "{label} changed B"
            );
        }
        std::fs::remove_dir_all(root).expect("temporary resume results are removed");
    }

    #[trace("NFR-160-AC-1")]
    #[test]
    fn report_ab_retains_a_failed_loaded_round_and_rejects_substitution() {
        let (root, a_path, b_path) = result_paths();
        let a_base = synthetic_side(Side::A, 1.0);
        let b_base = synthetic_side(Side::B, 1.0);
        let mut a = SideResults {
            side: Side::A,
            session_id: "test-session".to_owned(),
            host: "test-host".to_owned(),
            build_profile: "dev".to_owned(),
            rounds: Vec::new(),
        };
        let mut b = SideResults {
            side: Side::B,
            session_id: "test-session".to_owned(),
            host: "test-host".to_owned(),
            build_profile: "dev".to_owned(),
            rounds: Vec::new(),
        };
        let mut run_round = |side: Side, number: u8| {
            let base = match side {
                Side::A => &a_base,
                Side::B => &b_base,
            };
            let mut round = base.rounds[usize::from(number - 1)].clone();
            if side == Side::A && number == 3 {
                round.load_before = Measurement::success(LoadAverage {
                    one_minute: 97.0,
                    five_minutes: 88.0,
                    fifteen_minutes: 79.0,
                });
                round.axes.get_mut(&Axis::OverlapEmit).unwrap().insert(
                    10,
                    Measurement::failure("loaded round failed", "load=97.0; preserve this failure"),
                );
            }
            round
        };
        let error = super::run_scheduled_rounds(&a_path, &b_path, &mut a, &mut b, &mut run_round)
            .expect_err("the three-round report rejects the failed round persisted by run_ab");
        assert!(error.contains("A/B evidence failures"));
        let retained = super::read_results(&a_path).expect("A results remain readable");
        assert_eq!(retained.rounds.len(), usize::from(ROUNDS));
        assert_eq!(
            retained.rounds[2]
                .load_before
                .value
                .as_ref()
                .unwrap()
                .one_minute,
            97.0
        );
        let failed = &retained.rounds[2].axes[&Axis::OverlapEmit][&10];
        assert_eq!(failed.error.as_deref(), Some("loaded round failed"));
        assert_eq!(
            failed.output.as_deref(),
            Some("load=97.0; preserve this failure")
        );
        assert!(
            failed.value.is_none(),
            "no later value replaced the failure"
        );
        std::fs::remove_dir_all(root).expect("temporary A/B results are removed");
    }

    #[trace("NFR-160-AC-1")]
    #[test]
    fn report_ab_rejects_a_parse_call_regression() {
        let (root, a_path, b_path) = result_paths();
        let a = synthetic_side(Side::A, 1.0);
        let mut b = synthetic_side(Side::B, 1.0);
        b.rounds[0]
            .probes
            .get_mut(&10)
            .unwrap()
            .value
            .as_mut()
            .unwrap()
            .parse_calls_per_source_document = 2;
        super::persist_results(&a_path, &a).expect("A result file writes");
        super::persist_results(&b_path, &b).expect("B result file writes");

        let error = report_ab_files(&a_path, &b_path)
            .expect_err("the parse-call acceptance gate rejects a regression");
        assert!(error.contains("A/B evidence failures"));
        assert_eq!(
            super::read_results(&b_path).unwrap().rounds[0].probes[&10]
                .value
                .as_ref()
                .unwrap()
                .parse_calls_per_source_document,
            2
        );
        std::fs::remove_dir_all(root).expect("temporary A/B results are removed");
    }

    #[trace("NFR-160-AC-1")]
    #[test]
    fn report_ab_rejects_timing_and_rss_regressions_beyond_noise() {
        let (timing_root, timing_a_path, timing_b_path) = result_paths();
        let timing_a = synthetic_side(Side::A, 1.0);
        let timing_b = synthetic_side(Side::B, 1.1);
        super::persist_results(&timing_a_path, &timing_a).expect("timing A results write");
        super::persist_results(&timing_b_path, &timing_b).expect("timing B results write");
        let timing_error = report_ab_files(&timing_a_path, &timing_b_path)
            .expect_err("timing regression exceeds relative noise");
        assert!(
            timing_error.contains("package/overlap/emit M=10 exceeds A median plus session noise")
        );
        assert!(!timing_error.contains("peak RSS plus session noise"));
        std::fs::remove_dir_all(timing_root).expect("timing results are removed");

        let (rss_root, rss_a_path, rss_b_path) = result_paths();
        let rss_a = synthetic_side(Side::A, 1.0);
        let mut rss_b = synthetic_side(Side::B, 0.99);
        for round in &mut rss_b.rounds {
            for probe in round.probes.values_mut() {
                probe.value.as_mut().unwrap().peak_rss_kib += 10_000;
            }
        }
        super::persist_results(&rss_a_path, &rss_a).expect("RSS A results write");
        super::persist_results(&rss_b_path, &rss_b).expect("RSS B results write");
        let rss_error = report_ab_files(&rss_a_path, &rss_b_path)
            .expect_err("RSS regression exceeds relative noise");
        assert!(rss_error.contains("replay/request M=10 exceeds A peak RSS plus session noise"));
        assert!(
            !rss_error.contains("package/overlap/emit M=10 exceeds A median plus session noise")
        );
        std::fs::remove_dir_all(rss_root).expect("RSS results are removed");
    }

    #[trace("NFR-160-AC-1")]
    #[test]
    fn report_ab_rejects_missing_rows_and_incomplete_rounds() {
        let (root, a_path, b_path) = result_paths();
        let a = synthetic_side(Side::A, 1.0);
        let mut missing = synthetic_side(Side::B, 1.0);
        missing.rounds[2]
            .axes
            .get_mut(&Axis::OverlapRead)
            .unwrap()
            .remove(&10);
        missing.rounds[2].probes.remove(&500);
        super::persist_results(&a_path, &a).expect("A result file writes");
        super::persist_results(&b_path, &missing).expect("B result file writes");
        assert!(report_ab_files(&a_path, &b_path).is_err());

        missing.rounds.pop();
        super::persist_results(&b_path, &missing).expect("truncated B result file writes");
        let error =
            report_ab_files(&a_path, &b_path).expect_err("incomplete sessions are not accepted");
        assert!(error.contains("expected 3"));
        std::fs::remove_dir_all(root).expect("temporary A/B results are removed");
    }

    #[trace("NFR-160-AC-1")]
    #[test]
    fn aggregate_requires_one_exact_cell_file_set_from_one_live_session() {
        let (root, _, _) = result_paths();
        let a_dir = root.join("a");
        let b_dir = root.join("b");
        let target_dir = root.join("target");
        std::fs::create_dir_all(&a_dir).unwrap();
        std::fs::create_dir_all(&b_dir).unwrap();
        std::fs::create_dir_all(&target_dir).unwrap();
        std::fs::write(target_dir.join(super::MARKER), "live-session").unwrap();
        for axis in OVERLAP_AXES {
            for &size in axis.sizes() {
                let cell = Cell::Timing(axis);
                write_synthetic_cell(&a_dir, cell, size, Side::A, "live-session", 1.0);
                write_synthetic_cell(&b_dir, cell, size, Side::B, "live-session", 0.99);
            }
        }
        for size in OVERLAP_SIZES {
            write_synthetic_cell(&a_dir, Cell::Rss, size, Side::A, "live-session", 1.0);
            write_synthetic_cell(&b_dir, Cell::Rss, size, Side::B, "live-session", 0.99);
        }
        super::report_ab_aggregate(&a_dir, &b_dir, &target_dir)
            .expect("the complete same-session matrix reports successfully");

        let duplicate = b_dir.join(super::cell_filename(Cell::Rss, 500));
        let mut b_results = super::read_results(&duplicate).unwrap();
        b_results.session_id = "older-session".to_owned();
        super::persist_results(&duplicate, &b_results).unwrap();
        let stale_a_path = a_dir.join(super::cell_filename(Cell::Rss, 500));
        let mut stale_a = super::read_results(&stale_a_path).unwrap();
        stale_a.session_id = "older-session".to_owned();
        super::persist_results(&stale_a_path, &stale_a).unwrap();
        let error = super::report_ab_aggregate(&a_dir, &b_dir, &target_dir)
            .expect_err("results from a previous live session must not be combined");
        assert!(error.contains("active session"));

        let before = std::fs::read(&duplicate).unwrap();
        assert!(super::reserve_results(&duplicate, &b_results).is_err());
        assert_eq!(std::fs::read(&duplicate).unwrap(), before);
        std::fs::remove_dir_all(root).expect("temporary per-cell files are removed");
    }

    fn write_synthetic_cell(
        directory: &Path,
        cell: Cell,
        size: usize,
        side: Side,
        session_id: &str,
        multiplier: f64,
    ) {
        let mut results = synthetic_side(side, multiplier);
        results.session_id = session_id.to_owned();
        for round in &mut results.rounds {
            match cell {
                Cell::Timing(axis) => {
                    round.axes.retain(|name, _| *name == axis);
                    for sizes in round.axes.values_mut() {
                        sizes.retain(|candidate, _| *candidate == size);
                    }
                    round.overlap_probe_output.retain(|name, _| *name == axis);
                    for sizes in round.overlap_probe_output.values_mut() {
                        sizes.retain(|candidate, _| *candidate == size);
                    }
                    round.probes.clear();
                }
                Cell::Rss => {
                    round.axes.clear();
                    round.probes.retain(|candidate, _| *candidate == size);
                    round.overlap_probe_output.clear();
                }
            }
        }
        let path = directory.join(super::cell_filename(cell, size));
        super::persist_results(&path, &results).expect("synthetic per-cell result writes");
    }

    fn synthetic_side(side: Side, multiplier: f64) -> SideResults {
        let rounds = (1..=ROUNDS)
            .map(|number| {
                let round_factor = 1.0 + (f64::from(number) - 3.0) * 0.01;
                let axes = AXES
                    .into_iter()
                    .map(|axis| {
                        let axis_factor = match axis {
                            Axis::PackageEmit => 1.0,
                            Axis::PackageRead => 0.5,
                            Axis::ReplayRequest => 2.0,
                            Axis::OverlapEmit => 1.1,
                            Axis::OverlapRead => 0.6,
                            Axis::OverlapReplay => 2.2,
                        };
                        let estimates = axis
                            .sizes()
                            .iter()
                            .copied()
                            .map(|size| {
                                let milliseconds =
                                    size as f64 * axis_factor * round_factor * multiplier;
                                let stage_lines = super::candidate_stages(axis).iter().map(|stage| {
                                    format!("candidate-stage phase={stage} M={size} wall_ms={milliseconds}\n")
                                }).collect::<String>();
                                (
                                    size,
                                    Measurement {
                                        output: Some(stage_lines),
                                        ..Measurement::success(CriterionEstimate {
                                            milliseconds,
                                            ci_lower_milliseconds: milliseconds * 0.99,
                                            ci_upper_milliseconds: milliseconds * 1.01,
                                        })
                                    },
                                )
                            })
                            .collect::<BTreeMap<_, _>>();
                        (axis, estimates)
                    })
                    .collect::<BTreeMap<_, _>>();
                let probes = OVERLAP_SIZES
                    .into_iter()
                    .map(|size| {
                        (
                            size,
                            Measurement::success(ProbeEstimate {
                                milliseconds: size as f64 * round_factor * multiplier,
                                peak_rss_kib: 50_000 + u64::from(number),
                                parse_calls_per_source_document: 1,
                                source_documents: 1,
                            }),
                        )
                    })
                    .collect::<BTreeMap<_, _>>();
                let overlap_probe_output = [
                    Axis::OverlapEmit,
                    Axis::OverlapRead,
                    Axis::OverlapReplay,
                ]
                .into_iter()
                .map(|axis| {
                    let observations = axis
                        .sizes()
                        .iter()
                        .copied()
                        .map(|size| {
                            let (_, additions, bindings) = super::workload(size).unwrap();
                            let heap = (size as f64 * 100.0 * round_factor * multiplier) as u64;
                            let rss = (40_000.0 * round_factor * multiplier) as u64;
                            let temporal = if matches!(axis, Axis::OverlapReplay) {
                                let label = "temporal-clause-phase route=ClauseRunRequest::SampledTemporal trace=Timestamped";
                                format!(
                                    "\n{label} wall_ms={heap} peak_rss_kib={rss} temporal_phase_live_bytes={heap} temporal_phase_peak_bytes={heap} succeeded=true\nowner-at-peak {label} live_at_peak=[{heap}]"
                                )
                            } else {
                                String::new()
                            };
                            let stages = super::candidate_stages(axis).iter().map(|stage| {
                                let label = format!("candidate-stage-owner phase={stage} M={size}");
                                format!("\n{label} wall_ms={heap} peak_rss_kib={rss} phase_live_bytes={heap} phase_peak_bytes={heap} succeeded=true\nowner-at-peak {label} live_at_peak=[{heap}]")
                            }).collect::<String>();
                            let label = format!("axis={axis} M={size} sum_additions={additions} let_bindings={bindings}");
                            let reuse = if axis == Axis::OverlapRead {
                                format!("\nclause-root-reuse M={size} cold_graph_builds=3 warm_graph_builds=0 hits=1")
                            } else { String::new() };
                            (
                                size,
                                Measurement::success(format!(
                                    "{label} wall_ms={heap} phase_live_bytes={heap} phase_peak_bytes={heap} temporal_phase_peak_bytes={heap} peak_rss_kib={rss} succeeded=true\nowner-at-peak {label} live_at_peak=[{heap}]{temporal}{stages}{reuse}"
                                )),
                            )
                        })
                        .collect();
                    (axis, observations)
                })
                .collect();
                RoundResult {
                    number,
                    load_before: Measurement::success(LoadAverage {
                        one_minute: f64::from(number),
                        five_minutes: 2.0 * f64::from(number),
                        fifteen_minutes: 3.0 * f64::from(number),
                    }),
                    load_after: Measurement::success(LoadAverage {
                        one_minute: f64::from(number) + 0.5,
                        five_minutes: 2.0 * f64::from(number) + 0.5,
                        fifteen_minutes: 3.0 * f64::from(number) + 0.5,
                    }),
                    axes,
                    probes,
                    overlap_probe_output,
                }
            })
            .collect();
        SideResults {
            side,
            session_id: "test-session".to_owned(),
            host: "test-host".to_owned(),
            build_profile: "dev".to_owned(),
            rounds,
        }
    }

    fn result_paths() -> (PathBuf, PathBuf, PathBuf) {
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root = std::env::temp_dir().join(format!(
            "fsl-bench-package-report-{}-{stamp}",
            std::process::id()
        ));
        std::fs::create_dir_all(&root).expect("temporary result directory creates");
        (root.clone(), root.join("a.json"), root.join("b.json"))
    }
}
