// SPDX-License-Identifier: AGPL-3.0-or-later
//! Frozen mutex(3) fixture and guided-suite measurements for QSL-5090.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::simulation::model::{
    assess_bounded_model_coverage, sample_model, BoundedCoverageLimits, CoverageReplayPath,
    ModelSystem,
};
use ix_trace_rs::implements;
use serde_json::{json, Value};

use crate::route;
use crate::world::{Model, Operation, World, WorldError, AMPLE};

const PARTICIPANTS: usize = 3;
const WALK_HORIZON: usize = 17;
const COVERAGE_HORIZON: usize = 7;
const EXPECTED_COVERAGE_EDGES: usize = 67;
const EXPECTED_COVERAGE_PAIRS: usize = 216;
const MODEL_VERSION: &str = "qsl-5090-mutex3-reset-v1";

struct NoNegotiation;

impl fsl_analyze::analyze::document::Negotiate for NoNegotiation {
    fn negotiate(
        &mut self,
        _item: &fsl_analyze::analyze::ClaimItem,
        _candidates: &fsl_route::CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> std::result::Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        Ok((fsl_route::routing::RouteDisposition::Unsupported, None))
    }
}

/// A concrete state in the frozen three-participant mutex model.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct MutexState {
    /// Current owner, or zero when the lock is free.
    pub owner: u8,
    /// Participant phases: zero idle, one waiting, two critical.
    pub phases: [u8; PARTICIPANTS],
}

impl MutexState {
    fn initial() -> Self {
        Self {
            owner: 0,
            phases: [0; PARTICIPANTS],
        }
    }

    fn from_quint(state: &Value) -> Option<Self> {
        Some(Self {
            owner: quint_integer(state.get("owner")?)?,
            phases: [
                quint_integer(state.get("p1")?)?,
                quint_integer(state.get("p2")?)?,
                quint_integer(state.get("p3")?)?,
            ],
        })
    }
}

fn quint_integer(value: &Value) -> Option<u8> {
    value
        .get("#bigint")
        .and_then(Value::as_str)
        .and_then(|value| value.parse().ok())
        .or_else(|| value.as_u64().and_then(|value| u8::try_from(value).ok()))
}

/// One named application in the frozen graph.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct MutexEdge {
    /// Frozen operation identity.
    pub operation: String,
    /// Admitted source state.
    pub source: MutexState,
    /// Admitted target state.
    pub target: MutexState,
}

/// Reachable, operation-labelled graph for mutex(3) with a guarded reset.
#[derive(Clone, Debug)]
pub struct MutexGraph {
    /// States in deterministic breadth-first discovery order.
    pub states: Vec<MutexState>,
    /// Enabled operation edges in deterministic source/participant order.
    pub edges: Vec<MutexEdge>,
}

/// Build the frozen graph by exhaustively expanding the initial state.
#[implements("FR-1074-AC-4")]
pub fn mutex_graph() -> MutexGraph {
    let initial = MutexState::initial();
    let mut states = vec![initial];
    let mut indexes = BTreeMap::from([(initial, 0_usize)]);
    let mut pending = VecDeque::from([initial]);
    let mut edges = Vec::new();
    while let Some(source) = pending.pop_front() {
        for (operation, target) in mutex_successors(source) {
            edges.push(MutexEdge {
                operation,
                source,
                target,
            });
            if !indexes.contains_key(&target) {
                let index = states.len();
                indexes.insert(target, index);
                states.push(target);
                pending.push_back(target);
            }
        }
    }
    MutexGraph { states, edges }
}

fn mutex_successors(state: MutexState) -> Vec<(String, MutexState)> {
    let mut successors = Vec::with_capacity(10);
    for participant in 0..PARTICIPANTS {
        let number = participant + 1;
        if state.phases[participant] == 0 {
            let mut target = state;
            target.phases[participant] = 1;
            successors.push((format!("request{number}"), target));
        }
        if state.owner == 0 && state.phases[participant] == 1 {
            let mut target = state;
            target.owner = u8::try_from(number).expect("three participants fit u8");
            target.phases[participant] = 2;
            successors.push((format!("enter{number}"), target));
        }
        if state.owner == u8::try_from(number).expect("three participants fit u8")
            && state.phases[participant] == 2
        {
            let mut target = state;
            target.owner = 0;
            target.phases[participant] = 0;
            successors.push((format!("exit{number}"), target));
        }
    }
    if state != MutexState::initial() {
        successors.push(("reset".to_owned(), MutexState::initial()));
    }
    successors
}

/// Build the equivalent native FSL package and initial snapshot.
#[implements("FR-1074-AC-4")]
pub fn mutex_world(parser: &fsl_cst::ParserContext) -> Result<World, WorldError> {
    World::build_with_context(&mutex_model_variant(false), parser)
}

/// Build the source model used by the public QSL-5090 `fsl run` campaign.
pub fn mutex_model() -> Model {
    mutex_model_variant(false)
}

/// Build the intentional double-entry mutation by removing only enter2's
/// owner-free premise while preserving its phase and frame contracts.
#[implements("FR-1074-AC-4")]
pub fn broken_mutex_world(parser: &fsl_cst::ParserContext) -> Result<World, WorldError> {
    World::build_with_context(&mutex_model_variant(true), parser)
}

fn mutex_model_variant(allow_second_owner: bool) -> Model {
    let mut operations = Vec::with_capacity(10);
    let mut clauses = String::new();
    for participant in 1..=PARTICIPANTS {
        let phase = format!("p{participant}");
        for (name, modifies) in [
            (format!("request{participant}"), vec![phase.clone()]),
            (
                format!("enter{participant}"),
                vec!["owner".to_owned(), phase.clone()],
            ),
            (
                format!("exit{participant}"),
                vec!["owner".to_owned(), phase.clone()],
            ),
        ] {
            operations.push(Operation {
                name: name.clone(),
                parameters: Vec::new(),
                modifies: modifies.clone(),
            });
            match name.as_str() {
                "request1" | "request2" | "request3" => {
                    clauses.push_str(&format!(
                        "pre {name}Pre using v on M::Mutex::{name} {{ self.{phase} = 0 }}\n\
                         post {name}Post using v on M::Mutex::{name} {{ self.{phase} = 1 }}\n"
                    ));
                }
                _ if name.starts_with("enter") => {
                    let owner_premise = if allow_second_owner && name == "enter2" {
                        ""
                    } else {
                        "self.owner = 0 and "
                    };
                    clauses.push_str(&format!(
                        "pre {name}Pre using v on M::Mutex::{name} {{ {owner_premise}self.{phase} = 1 }}\n\
                         post {name}Post using v on M::Mutex::{name} {{ self.owner = {participant} and self.{phase} = 2 }}\n"
                    ));
                }
                _ => {
                    clauses.push_str(&format!(
                        "pre {name}Pre using v on M::Mutex::{name} {{ self.owner = {participant} and self.{phase} = 2 }}\n\
                         post {name}Post using v on M::Mutex::{name} {{ self.owner = 0 and self.{phase} = 0 }}\n"
                    ));
                }
            }
        }
    }
    operations.push(Operation {
        name: "reset".to_owned(),
        parameters: Vec::new(),
        modifies: vec!["owner", "p1", "p2", "p3"]
            .into_iter()
            .map(str::to_owned)
            .collect(),
    });
    clauses.push_str(
        "pre ResetPre using v on M::Mutex::reset { self.owner != 0 or self.p1 != 0 or self.p2 != 0 or self.p3 != 0 }\n\
         post ResetPost using v on M::Mutex::reset { self.owner = 0 and self.p1 = 0 and self.p2 = 0 and self.p3 = 0 }\n",
    );
    let package = "bench/qsl-5090";
    Model {
        package: package.to_owned(),
        object: "Mutex".to_owned(),
        population: "locks".to_owned(),
        symmetric: false,
        integers: vec![("Owner".to_owned(), 0, 3), ("Phase".to_owned(), 0, 2)],
        fields: vec![
            ("owner".to_owned(), format!("ix://{package}/Owner")),
            ("p1".to_owned(), format!("ix://{package}/Phase")),
            ("p2".to_owned(), format!("ix://{package}/Phase")),
            ("p3".to_owned(), format!("ix://{package}/Phase")),
        ],
        operations,
        profiles: String::new(),
        body: format!(
            "{clauses}\ninvariant MutualExclusion using v on M::Mutex at current {{ (self.p1 != 2 or self.p2 != 2) and (self.p1 != 2 or self.p3 != 2) and (self.p2 != 2 or self.p3 != 2) }}\n"
        ),
        objects: vec![(
            "mutex".to_owned(),
            vec![
                ("owner".to_owned(), 0),
                ("p1".to_owned(), 0),
                ("p2".to_owned(), 0),
                ("p3".to_owned(), 0),
            ],
        )],
        unrelated: 0,
    }
}

/// Native guided-suite result, with the serialized selected-path artifact size.
#[derive(Clone, Debug)]
pub struct NativeMeasure {
    /// Candidate count submitted to native selection.
    pub candidates: usize,
    /// Cases per immutable score window.
    pub window: usize,
    /// Maximum transitions in each independently selected walk.
    pub walk_horizon: usize,
    /// Seed used for the candidate sequence.
    pub seed: u64,
    /// End-to-end elapsed wall seconds, including selection and output.
    pub elapsed_seconds: f64,
    /// Number of distinct selected-walk edges executed.
    pub observed_edges: usize,
    /// Exact reachable-edge denominator under the declared bound.
    pub reachable_edges: usize,
    /// Number of distinct selected-walk consecutive pairs observed.
    pub observed_pairs: usize,
    /// Number of selected trace rows retained in the emitted artifact.
    pub retained_paths: usize,
    /// Total transitions emitted across selected paths.
    pub emitted_steps: usize,
    /// Transition count for each retained path, in artifact order.
    pub path_lengths: String,
    /// Prefix transitions needed before the selected suite reaches 95% of
    /// the frozen operation-labelled edge denominator.
    pub steps_to_95: Option<usize>,
    /// Serialized JSON bytes emitted for the suite artifact.
    pub artifact_bytes: usize,
    /// Persistent, complete emitted suite artifact path.
    pub artifact_path: String,
    /// Complete public `fsl run` request and result-writer time.
    pub guided_total_seconds: f64,
    /// Serialization and durable artifact-write time.
    pub output_seconds: f64,
    /// Peak resident set size measured by the current process after the run.
    pub peak_rss_kib: Option<u64>,
}

/// One baseline path's prefix, elapsed time and reached-95% disposition.
#[derive(Clone, Debug)]
pub struct CompetitorMeasure {
    /// Steps taken until 95% of the frozen edge set was first observed.
    pub steps_to_95: Option<usize>,
    /// Number of independent traces, each started at the frozen initial state.
    pub path_count: usize,
    /// Maximum transitions per independently restarted trace.
    pub walk_horizon: usize,
    /// Total transitions emitted across every independently restarted trace.
    pub total_steps: usize,
    /// Transition count per independently restarted path, in run order.
    pub path_lengths: String,
    /// Wall seconds including process startup and result serialization.
    pub elapsed_seconds: f64,
    /// Bytes returned by the competitor as its complete observed path artifact.
    pub artifact_bytes: usize,
    /// Durable JSONL path containing each exact external path output.
    pub artifact_path: String,
}

fn mutex_coverage_limits(candidates: usize) -> Result<BoundedCoverageLimits, String> {
    let max_suite_steps = candidates
        .checked_mul(WALK_HORIZON)
        .ok_or_else(|| "suite step bound overflow".to_owned())?;
    Ok(BoundedCoverageLimits {
        horizon: COVERAGE_HORIZON,
        max_path_steps: WALK_HORIZON,
        position_limit: 10_000,
        max_contexts: 4_096,
        max_transition_visits: 100_000,
        max_suite_paths: candidates,
        max_suite_steps,
        max_report_bytes: 16 << 20,
    })
}

/// Materialize the guided mutex request for an external Driver process.
///
/// # Errors
/// The destination already exists, the bounds are invalid, or a file cannot be written.
#[implements("NFR-141-AC-35")]
pub fn write_guided_mutex_case(
    directory: &Path,
    seed: u64,
    candidates: usize,
    window: usize,
    planted_fault: bool,
) -> Result<PathBuf, String> {
    let limits = mutex_coverage_limits(candidates)?;
    fs::create_dir(directory).map_err(|error| format!("create case directory: {error}"))?;
    write_guided_request(
        directory,
        &mutex_model_variant(planted_fault),
        seed,
        window,
        limits,
        if planted_fault { 2 } else { 1 },
    )
}

fn write_guided_request(
    directory: &Path,
    model: &Model,
    seed: u64,
    window: usize,
    limits: BoundedCoverageLimits,
    revision: u32,
) -> Result<PathBuf, String> {
    let window = std::num::NonZeroUsize::new(window)
        .ok_or_else(|| "guided window must be positive".to_owned())?;
    fs::write(directory.join("model.json"), model.document())
        .map_err(|error| format!("write model document: {error}"))?;
    fs::write(directory.join("program.native"), model.unit())
        .map_err(|error| format!("write native program: {error}"))?;
    fs::write(directory.join("initial.json"), model.snapshot())
        .map_err(|error| format!("write initial snapshot: {error}"))?;
    let source = |file: &str| {
        json!({
            "file": file,
            "authority": "qsl-5090",
            "identity": format!("qsl-5090:{MODEL_VERSION}:{file}"),
            "document": MODEL_VERSION,
            "formal_revision": revision
        })
    };
    let request_path = directory.join("run.json");
    let request_json = json!({
        "format": "native-run/1",
        "request": {
            "models": [{"format": "semantic-ir/2.0.0", "source": source("model.json")}],
            "program": {"source": source("program.native")},
            "model_based_test": {
                "clause": "MutualExclusion",
                "seed": seed,
                "max_cases": limits.max_suite_paths,
                "max_trace_length": limits.max_path_steps,
                "initial": "initial.json",
                "guided": {
                    "window_cases": window,
                    "walk_horizon": limits.max_path_steps,
                    "coverage": {
                        "horizon": limits.horizon,
                        "max_path_steps": limits.max_path_steps,
                        "position_limit": limits.position_limit,
                        "max_contexts": limits.max_contexts,
                        "max_transition_visits": limits.max_transition_visits,
                        "max_suite_paths": limits.max_suite_paths,
                        "max_suite_steps": limits.max_suite_steps,
                        "max_report_bytes": limits.max_report_bytes
                    }
                }
            }
        }
    });
    fs::write(
        &request_path,
        serde_json::to_vec(&request_json)
            .map_err(|error| format!("encode run request: {error}"))?,
    )
    .map_err(|error| format!("write run request: {error}"))?;
    Ok(request_path)
}

/// Write the mutex request, run it in-process, then validate its selected paths
/// outside the timed interval for benchmark accounting.
pub fn run_native(
    system: &ModelSystem<'_>,
    model: &Model,
    sampler: &DefinitionRef,
    seed: u64,
    candidates: usize,
    window: usize,
    artifact_dir: &Path,
) -> Result<NativeMeasure, String> {
    let coverage_limits = mutex_coverage_limits(candidates)?;
    let request_dir =
        tempfile::tempdir().map_err(|error| format!("create run directory: {error}"))?;
    let request_path =
        write_guided_request(request_dir.path(), model, seed, window, coverage_limits, 1)?;

    let mut negotiation = NoNegotiation;
    let mut request = fsl_command::command::RunRequest::new(&request_path, &mut negotiation);
    let started = Instant::now();
    let result = fsl_command::command::run(&mut request)
        .map_err(|error| format!("ordinary fsl run failed: {}", error.category()))?;
    let guided_total_seconds = started.elapsed().as_secs_f64();
    if result.exit_code != 0 {
        return Err(format!(
            "ordinary fsl run exited {}: {}",
            result.exit_code,
            result.value.as_value()
        ));
    }
    let output = result.value.as_value();
    let guided = output
        .get("model_based_test")
        .and_then(|model_test| model_test.get("guided"))
        .ok_or_else(|| format!("ordinary fsl run omitted guided result: {output}"))?;
    if guided.get("status").and_then(Value::as_str) != Some("bounded") {
        return Err(format!("guided result did not close: {guided}"));
    }
    let read_count = |field: &str| -> Result<usize, String> {
        guided
            .get("coverage")
            .and_then(|coverage| coverage.get(field))
            .and_then(Value::as_str)
            .ok_or_else(|| format!("guided result omitted coverage.{field}: {guided}"))?
            .parse()
            .map_err(|error| format!("invalid coverage.{field}: {error}"))
    };
    let reported_reachable_edges = read_count("feasible_edges")?;
    let reported_observed_edges = read_count("observed_edges")?;
    let reported_observed_pairs = read_count("observed_pairs")?;
    let selected = guided
        .get("selected_ordinals")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("guided result omitted selected_ordinals: {guided}"))?;
    let bounds = route::bounds(AMPLE);
    let mut context = route::root(&bounds);
    let mut selected_traces = Vec::with_capacity(selected.len());
    for ordinal in selected {
        let ordinal = ordinal
            .as_str()
            .ok_or_else(|| format!("guided ordinal is not a string: {ordinal}"))?
            .parse::<u64>()
            .map_err(|error| format!("invalid guided ordinal: {error}"))?;
        selected_traces.push(
            sample_model(
                system,
                10_000,
                sampler,
                seed,
                ordinal,
                WALK_HORIZON,
                &mut context,
            )
            .map_err(|error| format!("selected path validation failed: {error:?}"))?,
        );
    }
    let replay_paths: Vec<_> = selected_traces
        .iter()
        .map(|trace| CoverageReplayPath {
            initial: &trace.trace.initial,
            steps: &trace.trace.steps,
        })
        .collect();
    let mut validation_context = route::root(&bounds);
    let report = assess_bounded_model_coverage(
        system,
        &replay_paths,
        coverage_limits,
        &mut validation_context,
    )
    .map_err(|error| format!("out-of-clock selected-path validation failed: {error:?}"))?;
    if !matches!(
        report.closure,
        fsl_eval::simulation::model::BoundedCoverageClosure::ClosedWithinBound
    ) || report.feasible_edges.len() != EXPECTED_COVERAGE_EDGES
        || report.feasible_pairs.len() != EXPECTED_COVERAGE_PAIRS
    {
        return Err(format!(
            "validated denominator differs from frozen graph: closure={:?}; edges={}; pairs={}",
            report.closure,
            report.feasible_edges.len(),
            report.feasible_pairs.len()
        ));
    }
    if report.feasible_edges.len() != reported_reachable_edges
        || report.observed_edges.len() != reported_observed_edges
        || report.observed_pairs.len() != reported_observed_pairs
    {
        return Err(format!(
            "public route and out-of-clock validation disagree: reported={reported_reachable_edges}/{reported_observed_edges}/{reported_observed_pairs}; validated={}/{}/{}",
            report.feasible_edges.len(),
            report.observed_edges.len(),
            report.observed_pairs.len()
        ));
    }
    let emitted_steps: usize = selected_traces
        .iter()
        .map(|trace| trace.trace.steps.len())
        .sum();
    let path_lengths = selected_traces
        .iter()
        .map(|trace| trace.trace.steps.len().to_string())
        .collect::<Vec<_>>()
        .join("|");
    let threshold = report.feasible_edges.len().saturating_mul(95).div_ceil(100);
    let mut seen_edges = BTreeSet::new();
    let mut prefix_steps = 0;
    let mut steps_to_95 = None;
    for trace in &selected_traces {
        let mut source = trace.trace.initial.clone();
        for step in &trace.trace.steps {
            prefix_steps += 1;
            let edge = fsl_eval::simulation::model::ConcreteModelEdge {
                source: source.clone(),
                transition: step.transition.clone(),
                ordinal: step.ordinal,
                target: step.key.clone(),
            };
            source = step.key.clone();
            if report
                .feasible_edges
                .iter()
                .any(|feasible| feasible.as_ref() == &edge)
            {
                seen_edges.insert(edge);
            }
            if seen_edges.len() >= threshold {
                steps_to_95 = Some(prefix_steps);
                break;
            }
        }
        if steps_to_95.is_some() {
            break;
        }
    }
    let artifact = json!({
        "model": MODEL_VERSION,
        "seed": seed,
        "candidates": candidates,
        "window": window,
        "walk_horizon": WALK_HORIZON,
        "coverage_horizon": COVERAGE_HORIZON,
        "reachable_edges": report.feasible_edges.len(),
        "executed_edges": report.observed_edges.len(),
        "observed_pairs": report.observed_pairs.len(),
        "selected": selected_traces.iter().zip(selected).map(|(trace, ordinal)| {
            let mut source = trace.trace.initial.clone();
            let steps = trace.trace.steps.iter().map(|step| {
                let edge = json!({
                    "source": hex(source.as_bytes()),
                    "operation": step.transition.operation(),
                    "ordinal": step.ordinal,
                    "target": hex(step.key.as_bytes()),
                });
                source = step.key.clone();
                edge
            }).collect::<Vec<_>>();
            json!({
                "ordinal": ordinal,
                "initial": hex(trace.trace.initial.as_bytes()),
                "stopped": format!("{:?}", trace.trace.provenance.as_ref().map(|p| &p.stopped)),
                "steps": steps,
            })
        }).collect::<Vec<_>>(),
    });
    let output_started = Instant::now();
    fs::create_dir_all(artifact_dir).map_err(|error| {
        format!(
            "create artifact directory {}: {error}",
            artifact_dir.display()
        )
    })?;
    let artifact =
        serde_json::to_vec(&artifact).map_err(|error| format!("serialize artifact: {error}"))?;
    let artifact_name = format!("mutex3-reset-{seed}-{candidates}x{window}.json");
    let artifact_path = artifact_dir.join(artifact_name);
    fs::write(&artifact_path, &artifact)
        .map_err(|error| format!("write suite artifact {}: {error}", artifact_path.display()))?;
    let artifact_bytes = artifact.len();
    let output_seconds = output_started.elapsed().as_secs_f64();
    Ok(NativeMeasure {
        candidates,
        window,
        walk_horizon: WALK_HORIZON,
        seed,
        elapsed_seconds: guided_total_seconds + output_seconds,
        observed_edges: report.observed_edges.len(),
        reachable_edges: report.feasible_edges.len(),
        observed_pairs: report.observed_pairs.len(),
        retained_paths: selected_traces.len(),
        emitted_steps,
        path_lengths,
        steps_to_95,
        artifact_bytes,
        artifact_path: artifact_path
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned(),
        guided_total_seconds,
        output_seconds,
        peak_rss_kib: crate::rss::peak_rss_kib(),
    })
}

fn hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut result = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        result.push(char::from(HEX[usize::from(byte >> 4)]));
        result.push(char::from(HEX[usize::from(byte & 0xf)]));
    }
    result
}

/// Generate the exact finite GraphWalker model consumed by the CLI.
#[implements("FR-1074-AC-4")]
pub fn graphwalker_model(graph: &MutexGraph, walk_horizon: usize) -> Result<Value, String> {
    let state_ids: BTreeMap<_, _> = graph
        .states
        .iter()
        .copied()
        .enumerate()
        .map(|(index, state)| (state, format!("n{index}")))
        .collect();
    // GraphWalker counts both vertex and edge visits in `length(n)`. A
    // transition consumes two visits, followed by the destination vertex.
    let visit_horizon = walk_horizon
        .checked_mul(2)
        .and_then(|visits| visits.checked_add(1))
        .ok_or_else(|| {
            format!("GraphWalker visit horizon overflow for {walk_horizon} transitions")
        })?;
    Ok(json!({"models": [{
        "name": MODEL_VERSION,
        "generator": format!("random(length({visit_horizon}))"),
        // Every independently generated competitor trace starts at n0, the
        // frozen initial mutex state, matching each QSL selected walk restart.
        "startElementId": "n0",
        "vertices": graph.states.iter().enumerate().map(|(index, state)| json!({
            "name": format!("v_o{}_p{}{}{}", state.owner, state.phases[0], state.phases[1], state.phases[2]),
            "id": format!("n{index}"),
        })).collect::<Vec<_>>(),
        "edges": graph.edges.iter().enumerate().map(|(index, edge)| json!({
            "name": format!("e_{}", edge.operation),
            "id": format!("e{index}"),
            "sourceVertexId": state_ids.get(&edge.source),
            "targetVertexId": state_ids.get(&edge.target),
        })).collect::<Vec<_>>(),
    }]}))
}

/// Run one GraphWalker trace per QSL candidate, restarting each trace at the
/// frozen initial vertex and aggregating concrete edges across traces.
#[implements("FR-1074-AC-4")]
pub fn graphwalker_steps_to_95(
    executable: &Path,
    model: &Path,
    graph: &MutexGraph,
    seed: u64,
    edge_count: usize,
    path_count: usize,
    walk_horizon: usize,
    artifact_path: &Path,
) -> Result<CompetitorMeasure, String> {
    let started = Instant::now();
    create_artifact_parent(artifact_path)?;
    let mut artifact_file = File::create(artifact_path).map_err(|error| {
        format!(
            "create GraphWalker artifact {}: {error}",
            artifact_path.display()
        )
    })?;
    let mut visited = BTreeSet::<usize>::new();
    let threshold = edge_count.saturating_mul(95).div_ceil(100);
    let mut steps = 0;
    let mut path_lengths = Vec::with_capacity(path_count);
    let mut threshold_steps = None;
    let mut artifact_bytes = 0;
    for path_index in 0..path_count {
        let path_seed = restarted_seed(seed, path_index, path_count)?;
        let output = Command::new(executable)
            .arg("offline")
            .arg("-g")
            .arg(model)
            .arg("-s")
            .arg(path_seed.to_string())
            .output()
            .map_err(|error| format!("start GraphWalker path {path_index}: {error}"))?;
        if !output.status.success() {
            return Err(format!(
                "GraphWalker path {path_index} failed: {}",
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        artifact_bytes += output.stdout.len();
        retain_tool_path(
            &mut artifact_file,
            "graphwalker",
            seed,
            path_index,
            path_seed,
            &output.stdout,
            artifact_path,
        )?;
        let path_edges =
            parse_graphwalker_path(output.stdout.as_slice(), graph, path_index, walk_horizon)?;
        let path_steps = path_edges.len();
        for index in path_edges {
            steps += 1;
            visited.insert(index);
            if threshold_steps.is_none() && visited.len() >= threshold {
                threshold_steps = Some(steps);
            }
        }
        path_lengths.push(path_steps.to_string());
    }
    Ok(CompetitorMeasure {
        steps_to_95: threshold_steps,
        path_count,
        walk_horizon,
        total_steps: steps,
        path_lengths: path_lengths.join("|"),
        elapsed_seconds: started.elapsed().as_secs_f64(),
        artifact_bytes,
        artifact_path: artifact_path
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned(),
    })
}

fn parse_graphwalker_path(
    bytes: &[u8],
    graph: &MutexGraph,
    path_index: usize,
    walk_horizon: usize,
) -> Result<Vec<usize>, String> {
    let reader = BufReader::new(bytes);
    let mut edges = Vec::<usize>::with_capacity(walk_horizon);
    let mut expected_state = MutexState::initial();
    let mut current_vertex_seen = false;
    for line in reader.lines() {
        let line = line.map_err(|error| format!("read GraphWalker path: {error}"))?;
        let record: Value = serde_json::from_str(&line)
            .map_err(|error| format!("parse GraphWalker path: {error}: {line}"))?;
        let id = record
            .get("currentElementId")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                format!("GraphWalker path {path_index} record lacks a string currentElementId")
            })?;
        if let Some(index_text) = id.strip_prefix('n') {
            if current_vertex_seen {
                return Err(format!(
                    "GraphWalker path {path_index} emitted consecutive vertex id {id:?}"
                ));
            }
            let index = index_text.parse::<usize>().map_err(|error| {
                format!("GraphWalker path {path_index} emitted invalid vertex id {id:?}: {error}")
            })?;
            let state = graph.states.get(index).ok_or_else(|| {
                format!("GraphWalker path {path_index} emitted unknown vertex id {id:?}")
            })?;
            if *state != expected_state {
                return Err(format!(
                    "GraphWalker path {path_index} emitted vertex {id:?} for state {state:?}, expected {expected_state:?}"
                ));
            }
            current_vertex_seen = true;
            continue;
        }
        let Some(index_text) = id.strip_prefix('e') else {
            return Err(format!(
                "GraphWalker path {path_index} emitted unknown element id {id:?}"
            ));
        };
        if !current_vertex_seen {
            return Err(format!(
                "GraphWalker path {path_index} emitted edge {id:?} without its source vertex"
            ));
        }
        if edges.len() >= walk_horizon {
            return Err(format!(
                "GraphWalker path {path_index} exceeded the requested {walk_horizon}-transition horizon"
            ));
        }
        let index = index_text.parse::<usize>().map_err(|error| {
            format!("GraphWalker path {path_index} emitted invalid edge id {id:?}: {error}")
        })?;
        let edge = graph.edges.get(index).ok_or_else(|| {
            format!("GraphWalker path {path_index} emitted unknown edge id {id:?}")
        })?;
        if edge.source != expected_state {
            return Err(format!(
                "GraphWalker path {path_index} is disconnected at {id}: expected source {expected_state:?}, got {:?}",
                edge.source
            ));
        }
        expected_state = edge.target;
        current_vertex_seen = false;
        edges.push(index);
    }
    if edges.len() != walk_horizon {
        return Err(format!(
            "GraphWalker path {path_index} emitted {} transitions, expected {walk_horizon}",
            edges.len()
        ));
    }
    if !current_vertex_seen {
        return Err(format!(
            "GraphWalker path {path_index} ended before emitting the destination vertex"
        ));
    }
    Ok(edges)
}

fn create_artifact_parent(path: &Path) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|error| format!("create artifact directory {}: {error}", parent.display()))?;
    }
    Ok(())
}

fn retain_tool_path(
    file: &mut File,
    tool: &str,
    base_seed: u64,
    path_index: usize,
    path_seed: u64,
    output: &[u8],
    artifact_path: &Path,
) -> Result<(), String> {
    let output = std::str::from_utf8(output).map_err(|error| {
        format!("{tool} output for base seed {base_seed} path {path_index} is not UTF-8: {error}")
    })?;
    let record = json!({
        "tool": tool,
        "base_seed": base_seed,
        "path_index": path_index,
        "path_seed": path_seed,
        "output": output,
    });
    let encoded = serde_json::to_vec(&record)
        .map_err(|error| format!("encode {tool} retained path: {error}"))?;
    file.write_all(&encoded)
        .and_then(|()| file.write_all(b"\n"))
        .map_err(|error| {
            format!(
                "append {tool} artifact {}: {error}",
                artifact_path.display()
            )
        })
}

/// Map one benchmark row/path coordinate to a distinct external-tool seed.
/// Each base seed owns a disjoint interval of `path_count` seeds.
#[implements("FR-1074-AC-4")]
pub fn restarted_seed(base: u64, path_index: usize, path_count: usize) -> Result<u64, String> {
    let path_count =
        u64::try_from(path_count).map_err(|error| format!("convert path count to u64: {error}"))?;
    let path_index =
        u64::try_from(path_index).map_err(|error| format!("convert path index to u64: {error}"))?;
    if path_count == 0 || path_index >= path_count {
        return Err(format!(
            "restart path coordinate {path_index} is outside path count {path_count}"
        ));
    }
    base.checked_mul(path_count)
        .and_then(|first| first.checked_add(path_index))
        .ok_or_else(|| format!("restart seed overflow for base {base}, path {path_index}"))
}

/// Reject any restart-seed collision in the complete seed/path grid.
#[implements("FR-1074-AC-4")]
pub fn validate_restart_seed_grid(seeds: &[u64], path_count: usize) -> Result<(), String> {
    if path_count == 0 {
        return Err("restart path count must be positive".to_owned());
    }
    let mut coordinates = BTreeMap::<u64, (u64, usize)>::new();
    for base in seeds {
        for path_index in 0..path_count {
            let restart = restarted_seed(*base, path_index, path_count)?;
            if let Some((prior_base, prior_path)) = coordinates.insert(restart, (*base, path_index))
            {
                return Err(format!(
                    "restart seed {restart} collides between ({prior_base}, {prior_path}) and ({base}, {path_index})"
                ));
            }
        }
    }
    Ok(())
}

/// Run Quint's seeded Rust simulation and count exact state-to-state edges.
#[implements("FR-1074-AC-4")]
pub fn quint_steps_to_95(
    executable: &Path,
    model: &Path,
    output_path: &Path,
    seed: u64,
    graph: &MutexGraph,
    path_count: usize,
    walk_horizon: usize,
    artifact_path: &Path,
) -> Result<CompetitorMeasure, String> {
    let started = Instant::now();
    create_artifact_parent(artifact_path)?;
    let mut artifact_file = File::create(artifact_path)
        .map_err(|error| format!("create Quint artifact {}: {error}", artifact_path.display()))?;
    let edge_indexes: BTreeMap<_, _> = graph
        .edges
        .iter()
        .enumerate()
        .map(|(index, edge)| {
            (
                (edge.source, edge.target, operation_number(&edge.operation)),
                index,
            )
        })
        .collect();
    let mut visited = BTreeSet::new();
    let threshold = graph.edges.len().saturating_mul(95).div_ceil(100);
    let mut steps = 0;
    let mut path_lengths = Vec::with_capacity(path_count);
    let mut threshold_steps = None;
    let mut artifact_bytes = 0;
    for path_index in 0..path_count {
        let path_seed = restarted_seed(seed, path_index, path_count)?;
        let path_output = output_path.with_file_name(format!(
            "{}-path-{path_index}.itf.json",
            output_path
                .file_stem()
                .and_then(|stem| stem.to_str())
                .unwrap_or("quint")
        ));
        let output = Command::new(executable)
            .arg("run")
            .arg(model)
            .arg("--seed")
            .arg(path_seed.to_string())
            .arg("--max-samples")
            .arg("1")
            .arg("--max-steps")
            .arg(walk_horizon.to_string())
            .arg("--out-itf")
            .arg(&path_output)
            .arg("--no-invariant")
            .arg("--verbosity")
            .arg("0")
            .env(
                "QUINT_HOME",
                std::env::var_os("QUINT_HOME").unwrap_or_else(|| {
                    std::env::temp_dir()
                        .join("qsl-5090-quint-home")
                        .into_os_string()
                }),
            )
            .output()
            .map_err(|error| format!("start Quint path {path_index}: {error}"))?;
        if !output.status.success() {
            return Err(format!(
                "Quint path {path_index} failed: {}",
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        let itf_bytes =
            std::fs::read(&path_output).map_err(|error| format!("read Quint ITF: {error}"))?;
        artifact_bytes += itf_bytes.len();
        retain_tool_path(
            &mut artifact_file,
            "quint",
            seed,
            path_index,
            path_seed,
            &itf_bytes,
            artifact_path,
        )?;
        let itf: Value = serde_json::from_slice(&itf_bytes)
            .map_err(|error| format!("parse Quint ITF: {error}"))?;
        let states = itf
            .get("states")
            .and_then(Value::as_array)
            .ok_or_else(|| "Quint ITF has no states array".to_owned())?
            .iter()
            .map(|state| {
                Some((
                    MutexState::from_quint(state)?,
                    quint_integer(state.get("last")?)?,
                ))
            })
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| "Quint ITF has an unsupported state value".to_owned())?;
        require_quint_initial_state(&states, path_index)?;
        let path_steps = states.len().saturating_sub(1).min(walk_horizon);
        if path_steps == 0 {
            return Err(format!(
                "Quint path {path_index} emitted no transitions within the {walk_horizon}-step horizon"
            ));
        }
        path_lengths.push(path_steps.to_string());
        for pair in states.windows(2).take(path_steps) {
            let (source, _) = pair[0];
            let (target, operation) = pair[1];
            let Some(index) = edge_indexes.get(&(source, target, operation)) else {
                return Err(format!(
                    "Quint transition is outside frozen graph: {pair:?}"
                ));
            };
            visited.insert(*index);
            steps += 1;
            if threshold_steps.is_none() && visited.len() >= threshold {
                threshold_steps = Some(steps);
            }
        }
    }
    Ok(CompetitorMeasure {
        steps_to_95: threshold_steps,
        path_count,
        walk_horizon,
        total_steps: steps,
        path_lengths: path_lengths.join("|"),
        elapsed_seconds: started.elapsed().as_secs_f64(),
        artifact_bytes,
        artifact_path: artifact_path
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned(),
    })
}

#[implements("FR-1074-AC-4")]
fn require_quint_initial_state(
    states: &[(MutexState, u8)],
    path_index: usize,
) -> Result<(), String> {
    let Some((first_state, _)) = states.first() else {
        return Err(format!("Quint path {path_index} emitted no initial state"));
    };
    if *first_state != MutexState::initial() {
        return Err(format!(
            "Quint path {path_index} starts outside the frozen initial state: {first_state:?}"
        ));
    }
    Ok(())
}

fn operation_number(operation: &str) -> u8 {
    match operation {
        "request1" => 1,
        "enter1" => 2,
        "exit1" => 3,
        "request2" => 4,
        "enter2" => 5,
        "exit2" => 6,
        "request3" => 7,
        "enter3" => 8,
        "exit3" => 9,
        "reset" => 10,
        _ => 0,
    }
}

#[cfg(test)]
mod qsl_5090_tests {
    use super::{
        graphwalker_model, mutex_graph, parse_graphwalker_path, require_quint_initial_state,
        restarted_seed, retain_tool_path, validate_restart_seed_grid, MutexState,
    };
    use ix_trace_rs::trace;
    use std::fs::File;

    #[test]
    #[trace("FR-1074-AC-4")]
    fn restart_seed_grid_is_collision_free_for_full_campaign() {
        let seeds = (1..=30).collect::<Vec<u64>>();
        let path_count = 129;
        validate_restart_seed_grid(&seeds, path_count)
            .expect("the complete 30 by 129 grid has unique seeds");

        let mut coordinates = std::collections::BTreeSet::new();
        for base in &seeds {
            for path_index in 0..path_count {
                let seed = restarted_seed(*base, path_index, path_count)
                    .expect("each in-range coordinate maps without overflow");
                assert!(coordinates.insert(seed), "duplicate restart seed {seed}");
            }
        }
        assert_eq!(coordinates.len(), 30 * path_count);
    }

    #[test]
    #[trace("FR-1074-AC-4")]
    fn restart_seed_mapping_refuses_overflow_and_out_of_range_paths() {
        assert!(restarted_seed(u64::MAX, 0, 129).is_err());
        assert!(restarted_seed(1, 129, 129).is_err());
        assert!(restarted_seed(1, 0, 0).is_err());
        assert!(validate_restart_seed_grid(&[1, 1], 129).is_err());
    }

    #[test]
    #[trace("FR-1074-AC-4")]
    fn quint_path_refuses_noninitial_root_before_counting_edges() {
        let graph = mutex_graph();
        let noninitial = graph.edges[0].target;
        let states = [(noninitial, 0)];
        let refusal = require_quint_initial_state(&states, 4)
            .expect_err("a path from an arbitrary frozen state must not count");
        assert!(refusal.contains("starts outside the frozen initial state"));
    }

    #[test]
    #[trace("FR-1074-AC-4")]
    fn graphwalker_length_counts_vertices_and_edges_for_requested_transitions() {
        let graph = mutex_graph();
        let model = graphwalker_model(&graph, 17).expect("fixed GraphWalker horizon fits usize");

        assert_eq!(model["models"][0]["generator"], "random(length(35))");
    }

    #[test]
    #[trace("FR-1074-AC-4")]
    fn graphwalker_model_refuses_visit_horizon_overflow() {
        let graph = mutex_graph();
        let error = graphwalker_model(&graph, usize::MAX)
            .expect_err("an overflowing configured horizon cannot be represented");
        assert!(error.contains("visit horizon overflow"));
    }

    #[test]
    #[trace("FR-1074-AC-4")]
    fn graphwalker_path_parser_rejects_short_and_long_paths() {
        let graph = mutex_graph();
        let first = graph
            .edges
            .iter()
            .position(|edge| edge.source == MutexState::initial())
            .expect("the initial state has an outgoing edge");
        let second = graph
            .edges
            .iter()
            .position(|edge| edge.source == graph.edges[first].target)
            .expect("the first target has an outgoing edge");
        let short_path = graphwalker_tape(&graph, &[first]);
        let exact = parse_graphwalker_path(short_path.as_bytes(), &graph, 0, 1)
            .expect("one transition meets a one-transition limit");
        assert_eq!(exact, [first]);
        let short = parse_graphwalker_path(short_path.as_bytes(), &graph, 0, 2)
            .expect_err("a short GraphWalker path cannot stand in for the requested horizon");
        assert!(short.contains("emitted 1 transitions, expected 2"));

        let long_path = graphwalker_tape(&graph, &[first, second]);
        let long = parse_graphwalker_path(long_path.as_bytes(), &graph, 0, 1)
            .expect_err("extra GraphWalker transitions must not be silently truncated");
        assert!(long.contains("exceeded the requested 1-transition horizon"));
    }

    #[test]
    #[trace("FR-1074-AC-4")]
    fn graphwalker_path_parser_rejects_contradictory_vertex_records() {
        let graph = mutex_graph();
        let first = graph
            .edges
            .iter()
            .position(|edge| edge.source == MutexState::initial())
            .expect("the initial state has an outgoing edge");
        let initial_index = graph
            .states
            .iter()
            .position(|state| *state == MutexState::initial())
            .expect("the frozen graph contains its initial state");
        let wrong_start = graph
            .states
            .iter()
            .position(|state| *state != MutexState::initial())
            .expect("the graph contains a noninitial state");
        let target_index = graph
            .states
            .iter()
            .position(|state| *state == graph.edges[first].target)
            .expect("the selected edge target is a graph vertex");
        let wrong_target = graph
            .states
            .iter()
            .position(|state| *state != graph.edges[first].target)
            .expect("the graph has a state other than the selected edge target");

        let wrong_start_tape = format!(
            "{{\"currentElementId\":\"n{wrong_start}\"}}\n{{\"currentElementId\":\"e{first}\"}}\n{{\"currentElementId\":\"n{target_index}\"}}\n"
        );
        let wrong_start = parse_graphwalker_path(wrong_start_tape.as_bytes(), &graph, 0, 1)
            .expect_err("the first emitted vertex must be the frozen initial vertex");
        assert!(wrong_start.contains("expected"));

        let wrong_target_tape = format!(
            "{{\"currentElementId\":\"n{initial_index}\"}}\n{{\"currentElementId\":\"e{first}\"}}\n{{\"currentElementId\":\"n{wrong_target}\"}}\n"
        );
        let wrong_target = parse_graphwalker_path(wrong_target_tape.as_bytes(), &graph, 0, 1)
            .expect_err("the emitted destination vertex must match the edge target");
        assert!(wrong_target.contains("expected"));
    }

    fn graphwalker_tape(graph: &super::MutexGraph, edge_indices: &[usize]) -> String {
        let mut state = MutexState::initial();
        let mut tape = String::new();
        append_graphwalker_vertex(&mut tape, graph, state);
        for index in edge_indices {
            let edge = &graph.edges[*index];
            assert_eq!(edge.source, state, "the helper builds connected test paths");
            tape.push_str(&format!("{{\"currentElementId\":\"e{index}\"}}\n"));
            state = edge.target;
            append_graphwalker_vertex(&mut tape, graph, state);
        }
        tape
    }

    fn append_graphwalker_vertex(tape: &mut String, graph: &super::MutexGraph, state: MutexState) {
        let index = graph
            .states
            .iter()
            .position(|candidate| *candidate == state)
            .expect("the tape state belongs to the frozen graph");
        tape.push_str(&format!("{{\"currentElementId\":\"n{index}\"}}\n"));
    }

    #[test]
    #[trace("FR-1074-AC-4")]
    fn retained_tool_path_keeps_exact_output_and_restart_coordinates() {
        let temp = tempfile::tempdir().expect("temporary artifact directory");
        let path = temp.path().join("graphwalker.jsonl");
        let mut file = File::create(&path).expect("artifact file");
        let output = b"{\"currentElementId\":\"e3\"}\n";
        retain_tool_path(&mut file, "graphwalker", 2, 4, 262, output, &path)
            .expect("retain exact tool output");
        drop(file);

        let retained = std::fs::read_to_string(&path).expect("read retained artifact");
        let record: serde_json::Value =
            serde_json::from_str(retained.trim()).expect("artifact record is valid JSON");
        assert_eq!(record["base_seed"], 2);
        assert_eq!(record["path_index"], 4);
        assert_eq!(record["path_seed"], 262);
        assert_eq!(record["output"], "{\"currentElementId\":\"e3\"}\n");
    }
}
