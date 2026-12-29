// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-5090 mutex(3)+reset guided-suite and competitor measurements.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use filament_semantic_value::selection::DefinitionRef;
use fsl_bench::guided_suites::{
    graphwalker_model, graphwalker_steps_to_95, mutex_graph, mutex_world, quint_steps_to_95,
    run_native, run_native_with_proposals, validate_restart_seed_grid,
};
use fsl_cst::ParserContext;
use fsl_eval::simulation::model::{
    sample_model, shrink_model_trace, ModelFinding, ModelSystem, ModelTrace, SeededProposalLimits,
};
use ix_trace_rs::implements;
use serde_json::json;
use std::num::NonZeroUsize;
use tempfile::tempdir;

const SEEDS: [u64; 30] = [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30,
];
const GRAPHWALKER_DEFAULT: &str = "graphwalker";
const QUINT_DEFAULT: &str = "quint";
const QUINT_SOURCE: &str = include_str!("../../models/qsl-5090/Mutex.qnt");
const WALK_HORIZON: usize = 17;
const COVERAGE_HORIZON: usize = 7;
const MAIN_CANDIDATES: usize = 129;
const MAIN_WINDOW: usize = 8;

#[implements("FR-1074-AC-4")]
fn main() -> ExitCode {
    match measure() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("qsl-5090 benchmark failed: {error}");
            ExitCode::FAILURE
        }
    }
}

#[implements("FR-1074-AC-4")]
fn measure() -> Result<(), String> {
    let (nfr150_cpu_arms, artifact_override) = benchmark_options()?;
    let graph = mutex_graph();
    if graph.states.len() != 20 || graph.edges.len() != 67 {
        return Err(format!(
            "frozen mutex(3)+reset graph changed: expected 20 states/67 operation edges, observed {}/{}",
            graph.states.len(),
            graph.edges.len()
        ));
    }
    validate_restart_seed_grid(&SEEDS, 129)?;
    let parser = ParserContext::default();
    let world = mutex_world(&parser).map_err(|error| format!("build FSL world: {error}"))?;
    let bounds = fsl_bench::route::bounds(fsl_bench::world::AMPLE);
    let mut setup = fsl_bench::route::root(&bounds);
    let model_request = world.simulation();
    let max_candidates = model_request.limits.expansion.max_candidates;
    let system = ModelSystem::new(model_request, &mut setup)
        .map_err(|error| format!("prepare FSL model: {error:?}"))?;
    let sampler = DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1")
        .map_err(|error| format!("sampler identity: {error:?}"))?;
    let artifact_dir = artifact_override
        .or_else(|| std::env::var_os("QSL5090_ARTIFACT_DIR").map(PathBuf::from))
        .unwrap_or_else(|| {
            std::env::current_dir()
                .unwrap_or_else(|_| PathBuf::from("."))
                .join("target/qsl-5090-artifacts")
        });
    std::fs::create_dir_all(&artifact_dir).map_err(|error| {
        format!(
            "create configured artifact directory {}: {error}",
            artifact_dir.display()
        )
    })?;
    let temp = tempdir().map_err(|error| format!("create benchmark tempdir: {error}"))?;
    let graph_path = temp.path().join("Mutex.graphwalker.json");
    let graph_json = graphwalker_model(&graph, 17)?;
    let graphwalker_generator = graph_json["models"][0]["generator"]
        .as_str()
        .ok_or_else(|| "generated GraphWalker model has no generator string".to_owned())?;
    std::fs::write(
        &graph_path,
        serde_json::to_vec(&graph_json)
            .map_err(|error| format!("encode GraphWalker model: {error}"))?,
    )
    .map_err(|error| format!("write GraphWalker model: {error}"))?;
    let quint_path = temp.path().join("Mutex.qnt");
    std::fs::write(&quint_path, QUINT_SOURCE)
        .map_err(|error| format!("write Quint model: {error}"))?;
    let graphwalker = executable("GRAPHWALKER", GRAPHWALKER_DEFAULT);
    let quint = executable("QUINT", QUINT_DEFAULT);
    let qsl1907_edges = graph.edges.len();
    let source_revision = std::process::Command::new("git")
        .args(["rev-parse", "HEAD"])
        .output()
        .ok()
        .filter(|output| output.status.success())
        .map(|output| String::from_utf8_lossy(&output.stdout).trim().to_owned())
        .unwrap_or_else(|| "unavailable".to_owned());
    let source_hashes = std::process::Command::new("shasum")
        .args([
            "-a",
            "256",
            "fsl-bench/src/guided_suites.rs",
            "fsl-bench/src/bin/fsl-bench-guided-suites.rs",
            "fsl-bench/models/qsl-5090/Mutex.qnt",
            "fsl-bench/models/qsl-5090/Mutex.tla",
        ])
        .output()
        .ok()
        .filter(|output| output.status.success())
        .map(|output| {
            String::from_utf8_lossy(&output.stdout)
                .lines()
                .filter_map(|line| line.split_once(' ').map(|(digest, _)| digest))
                .collect::<Vec<_>>()
                .join(":")
        })
        .unwrap_or_else(|| "unavailable".to_owned());
    let graphwalker_model_path = artifact_dir.join("Mutex.graphwalker.json");
    let graphwalker_model_bytes = serde_json::to_vec(&graph_json)
        .map_err(|error| format!("encode retained GraphWalker model: {error}"))?;
    std::fs::write(&graphwalker_model_path, &graphwalker_model_bytes).map_err(|error| {
        format!(
            "write retained GraphWalker model {}: {error}",
            graphwalker_model_path.display()
        )
    })?;
    let quint_model_path = artifact_dir.join("Mutex.qnt");
    std::fs::write(&quint_model_path, QUINT_SOURCE).map_err(|error| {
        format!(
            "write retained Quint model {}: {error}",
            quint_model_path.display()
        )
    })?;
    let graphwalker_model_sha256 = sha256_file(&graphwalker_model_path)?;
    let quint_model_sha256 = sha256_file(&quint_model_path)?;
    let manifest_path = artifact_dir.join("manifest.json");
    let manifest = serde_json::to_vec_pretty(&serde_json::json!({
        "model": "qsl-5090-mutex3-reset-v1",
        "states": graph.states.len(),
        "edges": graph.edges.len(),
        "coverage_horizon": COVERAGE_HORIZON,
        "candidate_walk_horizon": WALK_HORIZON,
        "main_candidates": MAIN_CANDIDATES,
        "main_window": MAIN_WINDOW,
        "native_artifact_path_pattern": "mutex3-reset-{seed}-{candidate_count}x{window}.json",
        "mutation_artifact": "mutex3-reset-double-entry-shrunk.json",
        "seeds": SEEDS,
        "restart_seed_mapping": "checked(base_seed * path_count + zero_based_path_index)",
        "restart_path_count": 129,
        "source_files_sha256_order": [
            "fsl-bench/src/guided_suites.rs",
            "fsl-bench/src/bin/fsl-bench-guided-suites.rs",
            "fsl-bench/models/qsl-5090/Mutex.qnt",
            "fsl-bench/models/qsl-5090/Mutex.tla",
        ],
        "graphwalker_tool": "1.0.4@be3810ea0577f44fe36b9c209d9db7cb70e0e8c8",
        "graphwalker_executable": graphwalker.file_name().unwrap_or_default().to_string_lossy(),
        "graphwalker_options": ["offline", "-g", "model", "-s", "restart_seed"],
        "graphwalker_model_sha256": graphwalker_model_sha256,
        "quint_tool": "0.35.1",
        "quint_executable": quint.file_name().unwrap_or_default().to_string_lossy(),
        "quint_options": ["run", "--seed", "restart_seed", "--max-samples", "1", "--max-steps", WALK_HORIZON, "--out-itf", "--no-invariant", "--verbosity", "0"],
        "quint_model_sha256": quint_model_sha256,
        "graphwalker_model": graphwalker_model_path.file_name().unwrap_or_default().to_string_lossy(),
        "quint_model": quint_model_path.file_name().unwrap_or_default().to_string_lossy(),
        "graphwalker_artifact_path_pattern": "graphwalker-{run_kind}-seed-{base_seed}-paths-{path_count}-window-{window}.jsonl",
        "quint_artifact_path_pattern": "quint-{run_kind}-seed-{base_seed}-paths-{path_count}-window-{window}.jsonl",
        "tool_artifact_record_format": "JSONL; output field is exact UTF-8 GraphWalker stdout or Quint ITF text",
        "fsl_revision": &source_revision,
        "source_file_sha256_ordered": &source_hashes,
    }))
    .map_err(|error| format!("encode retained run manifest: {error}"))?;
    std::fs::write(&manifest_path, &manifest).map_err(|error| {
        format!(
            "write retained run manifest {}: {error}",
            manifest_path.display()
        )
    })?;
    println!(
        "meta,model={},states={},edges={},reset=guarded-to-initial,main_candidates=129,main_walk_horizon=17,main_window=8,coverage_horizon=7,seed_count={},artifact_root=QSL5090_ARTIFACT_DIR,manifest=manifest.json,fsl_revision={},source_file_sha256_ordered={},graphwalker=1.0.4@be3810ea0577f44fe36b9c209d9db7cb70e0e8c8,graphwalker_generator={graphwalker_generator},graphwalker_configured_visits=35,graphwalker_verified_transitions=17,graphwalker_start=n0,quint=0.35.1,quint_options=run,--seed,--max-samples=1,--max-steps=17,--out-itf,--no-invariant,--verbosity=0,rust_backend=true,competitor_restart=one-initial-state-trace-per-qsl-candidate,competitor_seed=checked(base*path_count+zero_based_path_index)",
        "qsl-5090-mutex3-reset-v1",
        graph.states.len(),
        graph.edges.len(),
        SEEDS.len(),
        source_revision,
        source_hashes,
    );
    measure_mutation_shrink(&sampler, &artifact_dir)?;
    println!("kind,seed,candidates,window,qsl_walk_horizon,qsl_edges,qsl_reachable,qsl_pairs,qsl_paths,qsl_path_lengths,qsl_steps,qsl_effects,qsl_steps95,qsl_artifact_bytes,qsl_guided_total_seconds,qsl_selection_seconds,qsl_replay_seconds,qsl_effects_seconds,qsl_output_seconds,qsl_total_seconds,qsl_peak_rss_process_highwater_kib,qsl_artifact_path,graphwalker_steps95,graphwalker_paths,graphwalker_walk_horizon,graphwalker_path_lengths,graphwalker_total_steps,graphwalker_artifact_bytes,graphwalker_seconds,quint_steps95,quint_paths,quint_walk_horizon,quint_path_lengths,quint_total_steps,quint_artifact_bytes,quint_seconds,ratio_to_fastest_competitor_steps,graphwalker_artifact_path,quint_artifact_path,restart_policy");

    if let Some(window_text) = std::env::var("QSL5090_EXPERIMENT_WINDOW").ok() {
        let window = window_text
            .parse::<usize>()
            .ok()
            .filter(|value| *value > 0)
            .ok_or_else(|| "QSL5090_EXPERIMENT_WINDOW must be a positive integer".to_owned())?;
        let experiment_kind = if window == 129 {
            "diagnostic-129x129"
        } else {
            "window-experiment"
        };
        let mut experiment_ratios = Vec::new();
        let mut reached = 0;
        println!(
            "experiment,kind={experiment_kind},candidates=129,walk_horizon=17,window={window},coverage_horizon=7,competitor_paths=qsl-candidates,competitor_restart=initial-per-path"
        );
        for seed in SEEDS {
            let qsl = run_native(&system, &sampler, seed, 129, window, &artifact_dir)?;
            if qsl.reachable_edges != qsl1907_edges {
                return Err(format!(
                    "window experiment denominator differs from frozen graph at seed {seed}: {} != {}",
                    qsl.reachable_edges, qsl1907_edges
                ));
            }
            if qsl.steps_to_95.is_none() {
                print_row(
                    experiment_kind,
                    &qsl,
                    None,
                    0,
                    0.0,
                    None,
                    0,
                    0.0,
                    f64::NAN,
                    None,
                    None,
                );
                continue;
            }
            let graphwalker_artifact = competitor_artifact_path(
                &artifact_dir,
                "graphwalker",
                experiment_kind,
                seed,
                qsl.candidates,
                window,
            );
            let graphwalker_run = graphwalker_steps_to_95(
                &graphwalker,
                &graph_path,
                &graph,
                seed,
                graph.edges.len(),
                qsl.candidates,
                qsl.walk_horizon,
                &graphwalker_artifact,
            )?;
            let quint_output = temp.path().join(format!("quint-{seed}.itf.json"));
            let quint_artifact = competitor_artifact_path(
                &artifact_dir,
                "quint",
                experiment_kind,
                seed,
                qsl.candidates,
                window,
            );
            let quint_run = quint_steps_to_95(
                &quint,
                &quint_path,
                &quint_output,
                seed,
                &graph,
                qsl.candidates,
                qsl.walk_horizon,
                &quint_artifact,
            )?;
            validate_restart_alignment(&qsl, &graphwalker_run, &quint_run)?;
            let ratio = match (
                qsl.steps_to_95,
                graphwalker_run.steps_to_95,
                quint_run.steps_to_95,
            ) {
                (Some(qsl_steps), Some(graphwalker_steps), Some(quint_steps)) => {
                    reached += 1;
                    let fastest = graphwalker_steps.min(quint_steps);
                    let ratio = qsl_steps as f64 / fastest as f64;
                    experiment_ratios.push(ratio);
                    ratio
                }
                _ => f64::NAN,
            };
            print_row(
                experiment_kind,
                &qsl,
                graphwalker_run.steps_to_95,
                graphwalker_run.artifact_bytes,
                graphwalker_run.elapsed_seconds,
                quint_run.steps_to_95,
                quint_run.artifact_bytes,
                quint_run.elapsed_seconds,
                ratio,
                Some(&graphwalker_run),
                Some(&quint_run),
            );
        }
        if reached == SEEDS.len() {
            let median_ratio = median(&mut experiment_ratios);
            println!(
                "experiment_summary,kind={experiment_kind},candidates=129,walk_horizon=17,window={window},coverage_horizon=7,seeds_reaching_95={reached},median_steps_ratio={median_ratio:.4},target_ratio_le_1.25={}",
                median_ratio <= 1.25
            );
        } else {
            println!(
                "experiment_summary,kind={experiment_kind},candidates=129,walk_horizon=17,window={window},coverage_horizon=7,seeds_reaching_95={reached},seed_count={},median_steps_ratio=not-applicable",
                SEEDS.len()
            );
        }
        return Ok(());
    }

    if std::env::var_os("QSL5090_CONTROL_11X2").is_some() {
        println!(
            "experiment,kind=control-11x2,candidates=11,walk_horizon=17,window=2,coverage_horizon=7,seed_count={}",
            SEEDS.len()
        );
        let mut minimum_edges = usize::MAX;
        let mut minimum_pairs = usize::MAX;
        for seed in SEEDS {
            let qsl = run_native(&system, &sampler, seed, 11, 2, &artifact_dir)?;
            if qsl.reachable_edges != qsl1907_edges {
                return Err(format!(
                    "11x2 control denominator differs at seed {seed}: {} != {}",
                    qsl.reachable_edges, qsl1907_edges
                ));
            }
            minimum_edges = minimum_edges.min(qsl.observed_edges);
            minimum_pairs = minimum_pairs.min(qsl.observed_pairs);
            print_row(
                "control-11x2",
                &qsl,
                None,
                0,
                0.0,
                None,
                0,
                0.0,
                f64::NAN,
                None,
                None,
            );
        }
        println!(
            "experiment_summary,kind=control-11x2,candidates=11,walk_horizon=17,window=2,coverage_horizon=7,seeds={},min_edges={minimum_edges},min_pairs={minimum_pairs}",
            SEEDS.len()
        );
        return Ok(());
    }

    if nfr150_cpu_arms || std::env::var_os("QSL5090_NFR150_CPU_ARMS").is_some() {
        return measure_nfr150_cpu_arms(
            &system,
            &sampler,
            &artifact_dir,
            qsl1907_edges,
            max_candidates,
        );
    }

    let mut main_ratios = Vec::with_capacity(SEEDS.len());
    let mut main_qsl_seconds = Vec::with_capacity(SEEDS.len());
    let mut main_graphwalker_seconds = Vec::with_capacity(SEEDS.len());
    let mut main_quint_seconds = Vec::with_capacity(SEEDS.len());
    let mut minimum_pairs = usize::MAX;
    let threshold = graph.edges.len().saturating_mul(95).div_ceil(100);
    for seed in SEEDS {
        let qsl = run_native(&system, &sampler, seed, 129, 8, &artifact_dir)?;
        if qsl.reachable_edges != qsl1907_edges {
            return Err(format!(
                "native denominator differs from frozen graph: {} != {}",
                qsl.reachable_edges, qsl1907_edges
            ));
        }
        if qsl.observed_edges < threshold {
            return Err(format!(
                "QSL seed {seed} observed only {} of {} edges; 95% threshold is {threshold}",
                qsl.observed_edges, qsl.reachable_edges
            ));
        }
        if qsl.observed_pairs < 11 {
            return Err(format!(
                "QSL seed {seed} retained only {} concrete pairs; minimum is 11",
                qsl.observed_pairs
            ));
        }
        minimum_pairs = minimum_pairs.min(qsl.observed_pairs);
        let qsl_steps95 = qsl
            .steps_to_95
            .ok_or_else(|| format!("QSL seed {seed} emitted no 95% prefix"))?;
        let graphwalker_artifact = competitor_artifact_path(
            &artifact_dir,
            "graphwalker",
            "main-129x8",
            seed,
            qsl.candidates,
            qsl.window,
        );
        let graphwalker_run = graphwalker_steps_to_95(
            &graphwalker,
            &graph_path,
            &graph,
            seed,
            graph.edges.len(),
            qsl.candidates,
            qsl.walk_horizon,
            &graphwalker_artifact,
        )?;
        let quint_output = temp.path().join(format!("quint-{seed}.itf.json"));
        let quint_artifact = competitor_artifact_path(
            &artifact_dir,
            "quint",
            "main-129x8",
            seed,
            qsl.candidates,
            qsl.window,
        );
        let quint_run = quint_steps_to_95(
            &quint,
            &quint_path,
            &quint_output,
            seed,
            &graph,
            qsl.candidates,
            qsl.walk_horizon,
            &quint_artifact,
        )?;
        validate_restart_alignment(&qsl, &graphwalker_run, &quint_run)?;
        let graphwalker_steps = graphwalker_run
            .steps_to_95
            .ok_or_else(|| format!("GraphWalker did not reach 95% edge coverage at seed {seed}"))?;
        let quint_steps = quint_run
            .steps_to_95
            .ok_or_else(|| format!("Quint did not reach 95% edge coverage at seed {seed}"))?;
        let competitor_steps = graphwalker_steps.min(quint_steps);
        let ratio = qsl_steps95 as f64 / competitor_steps as f64;
        main_ratios.push(ratio);
        main_qsl_seconds.push(qsl.elapsed_seconds);
        main_graphwalker_seconds.push(graphwalker_run.elapsed_seconds);
        main_quint_seconds.push(quint_run.elapsed_seconds);
        print_row(
            "main-129x8",
            &qsl,
            graphwalker_run.steps_to_95,
            graphwalker_run.artifact_bytes,
            graphwalker_run.elapsed_seconds,
            quint_run.steps_to_95,
            quint_run.artifact_bytes,
            quint_run.elapsed_seconds,
            ratio,
            Some(&graphwalker_run),
            Some(&quint_run),
        );
    }

    let mut control_seconds = Vec::with_capacity(SEEDS.len());
    for seed in SEEDS {
        let qsl = run_native(&system, &sampler, seed, 11, 2, &artifact_dir)?;
        if qsl.reachable_edges != qsl1907_edges {
            return Err("11x2 control denominator differs from frozen graph".to_owned());
        }
        control_seconds.push(qsl.elapsed_seconds);
        print_row(
            "control-11x2",
            &qsl,
            None,
            0,
            0.0,
            None,
            0,
            0.0,
            f64::NAN,
            None,
            None,
        );
    }

    let main_median_ratio = median(&mut main_ratios);
    let qsl_median = median(&mut main_qsl_seconds);
    let fastest_competitor_median =
        median(&mut main_graphwalker_seconds).min(median(&mut main_quint_seconds));
    let _cpu_ratio = qsl_median / fastest_competitor_median;
    let _control_median = median(&mut control_seconds);
    println!(
        "summary,main_candidates=129,main_walk_horizon=17,main_window=8,coverage_horizon=7,main_seeds={},control_candidates=11,control_window=2,control_seeds={},median_steps_ratio={main_median_ratio:.4},qsl_warm_median_seconds={qsl_median:.6},graphwalker_warm_median_seconds={:.6},quint_warm_median_seconds={:.6},external_competitor_fastest_warm_median_seconds={fastest_competitor_median:.6},nfr150_status=unqualified_missing_paired_tuned_cpu_baselines,nfr150_pass=false,retained_pair_min={minimum_pairs},external_artifact_bytes=recorded_per_run",
        SEEDS.len(),
        SEEDS.len(),
        median(&mut main_graphwalker_seconds),
        median(&mut main_quint_seconds),
    );
    if main_median_ratio > 1.25 {
        return Err(format!(
            "QSL-5090 primary 30-seed median step ratio {main_median_ratio:.4} exceeds the 1.25 acceptance ceiling"
        ));
    }
    Ok(())
}

fn benchmark_options() -> Result<(bool, Option<PathBuf>), String> {
    let mut nfr150_cpu_arms = false;
    let mut artifact_dir = None;
    let mut arguments = std::env::args_os().skip(1);
    while let Some(argument) = arguments.next() {
        match argument.to_str() {
            Some("--nfr150-cpu-arms") => nfr150_cpu_arms = true,
            Some("--artifact-dir") => {
                let path = arguments
                    .next()
                    .map(PathBuf::from)
                    .ok_or_else(|| "--artifact-dir requires a path".to_owned())?;
                artifact_dir = Some(path);
            }
            Some(other) => return Err(format!("unknown benchmark argument {other:?}")),
            None => return Err("benchmark arguments must be valid UTF-8".to_owned()),
        }
    }
    Ok((nfr150_cpu_arms, artifact_dir))
}

fn measure_nfr150_cpu_arms(
    system: &ModelSystem<'_>,
    sampler: &DefinitionRef,
    artifact_dir: &Path,
    reachable_edges: usize,
    max_candidates: u64,
) -> Result<(), String> {
    const PAIR_SEEDS: [u64; 11] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    const CANDIDATES: usize = 129;
    const WINDOW: usize = 8;
    let available = std::thread::available_parallelism()
        .map_err(|error| format!("read host parallelism for NFR-150: {error}"))?;
    if available.get() < 2 {
        return Err(format!(
            "NFR-150 multicore CPU arm requires at least two admitted workers, host reports {}",
            available.get()
        ));
    }
    let workers = available.min(NonZeroUsize::new(4).expect("four is nonzero"));
    let walk_steps = u64::try_from(WALK_HORIZON)
        .map_err(|error| format!("convert NFR-150 walk horizon to u64: {error}"))?;
    let window_cases = u64::try_from(WINDOW)
        .map_err(|error| format!("convert NFR-150 window size to u64: {error}"))?;
    let candidate_visits = walk_steps
        .checked_add(1)
        .and_then(|draws_per_case| draws_per_case.checked_mul(window_cases))
        .and_then(|visits| visits.checked_mul(max_candidates))
        .ok_or_else(|| "NFR-150 proposal candidate-visit reservation overflow".to_owned())?;
    let proposals = SeededProposalLimits {
        workers,
        window_cases: NonZeroUsize::new(WINDOW).expect("window is nonzero"),
        scratch_bytes: 256 * 1024 * 1024,
        return_bytes: 16 * 1024 * 1024,
        // Match ProposalCursor's preflight reservation so the host scratch
        // and return-byte limits, not an unrelated lower cap, govern work.
        candidate_visits,
    };

    println!(
        "nfr150_cpu_meta,model=qsl-5090-mutex3-reset-v1,candidates={CANDIDATES},window={WINDOW},walk_horizon={WALK_HORIZON},coverage_horizon={COVERAGE_HORIZON},paired_observations={},serial=guided-native-no-proposals,multicore=guided-native-validated-cpu-proposals,proposal_workers={},host_parallelism={},warmup_seed=0,artifact_parity=byte-for-byte",
        PAIR_SEEDS.len(),
        workers.get(),
        available.get(),
    );

    let warm_serial = run_native_with_proposals(
        system,
        sampler,
        0,
        CANDIDATES,
        WINDOW,
        artifact_dir,
        Some("nfr150-serial-warmup"),
        None,
    )?;
    let warm_multicore = run_native_with_proposals(
        system,
        sampler,
        0,
        CANDIDATES,
        WINDOW,
        artifact_dir,
        Some("nfr150-multicore-warmup"),
        Some(proposals),
    )?;
    let warm_parity = artifacts_equal(artifact_dir, &warm_serial, &warm_multicore)?;
    if !warm_parity {
        return Err("NFR-150 warmup CPU arms emitted different suite artifacts".to_owned());
    }

    println!("seed,serial_seconds,multicore_seconds,multicore_over_serial,serial_bytes,multicore_bytes,artifact_equal,multicore_validated_windows,multicore_matching_cases,multicore_mismatched_cases,serial_artifact,multicore_artifact");
    let mut serial_times = Vec::with_capacity(PAIR_SEEDS.len());
    let mut multicore_times = Vec::with_capacity(PAIR_SEEDS.len());
    let mut observations = Vec::with_capacity(PAIR_SEEDS.len());
    let mut all_multicore_admitted = true;
    for (index, seed) in PAIR_SEEDS.into_iter().enumerate() {
        let (serial, multicore) = if index % 2 == 0 {
            (
                run_native_with_proposals(
                    system,
                    sampler,
                    seed,
                    CANDIDATES,
                    WINDOW,
                    artifact_dir,
                    Some("nfr150-serial"),
                    None,
                )?,
                run_native_with_proposals(
                    system,
                    sampler,
                    seed,
                    CANDIDATES,
                    WINDOW,
                    artifact_dir,
                    Some("nfr150-multicore"),
                    Some(proposals),
                )?,
            )
        } else {
            let multicore = run_native_with_proposals(
                system,
                sampler,
                seed,
                CANDIDATES,
                WINDOW,
                artifact_dir,
                Some("nfr150-multicore"),
                Some(proposals),
            )?;
            let serial = run_native_with_proposals(
                system,
                sampler,
                seed,
                CANDIDATES,
                WINDOW,
                artifact_dir,
                Some("nfr150-serial"),
                None,
            )?;
            (serial, multicore)
        };
        if serial.reachable_edges != reachable_edges || multicore.reachable_edges != reachable_edges
        {
            return Err(format!(
                "NFR-150 seed {seed} denominator differs from frozen graph"
            ));
        }
        let artifact_equal = artifacts_equal(artifact_dir, &serial, &multicore)?;
        if !artifact_equal {
            return Err(format!(
                "NFR-150 serial and multicore artifacts differ for seed {seed}"
            ));
        }
        let ratio = multicore.elapsed_seconds / serial.elapsed_seconds;
        all_multicore_admitted &= multicore.proposal_stats.validated_windows > 0
            && multicore.proposal_stats.matching_cases == CANDIDATES as u64
            && multicore.proposal_stats.mismatched_cases == 0;
        serial_times.push(serial.elapsed_seconds);
        multicore_times.push(multicore.elapsed_seconds);
        println!(
            "{seed},{:.6},{:.6},{ratio:.6},{},{},{artifact_equal},{},{},{},{},{}",
            serial.elapsed_seconds,
            multicore.elapsed_seconds,
            serial.artifact_bytes,
            multicore.artifact_bytes,
            multicore.proposal_stats.validated_windows,
            multicore.proposal_stats.matching_cases,
            multicore.proposal_stats.mismatched_cases,
            serial.artifact_path,
            multicore.artifact_path,
        );
        observations.push(json!({
            "seed": seed,
            "serial_seconds": serial.elapsed_seconds,
            "multicore_seconds": multicore.elapsed_seconds,
            "multicore_over_serial": ratio,
            "serial_artifact": serial.artifact_path,
            "multicore_artifact": multicore.artifact_path,
            "serial_artifact_sha256": sha256_file(&artifact_dir.join(&serial.artifact_path))?,
            "multicore_artifact_sha256": sha256_file(&artifact_dir.join(&multicore.artifact_path))?,
            "artifact_equal": artifact_equal,
            "serial_bytes": serial.artifact_bytes,
            "multicore_bytes": multicore.artifact_bytes,
            "multicore_proposal_stats": {
                "validated_windows": multicore.proposal_stats.validated_windows,
                "matching_cases": multicore.proposal_stats.matching_cases,
                "mismatched_cases": multicore.proposal_stats.mismatched_cases,
                "discarded_windows": multicore.proposal_stats.discarded_windows,
            },
        }));
    }

    let serial_median = median(&mut serial_times);
    let multicore_median = median(&mut multicore_times);
    let ratio = multicore_median / serial_median;
    let manifest_path = artifact_dir.join("nfr150-cpu-arms.json");
    let manifest = serde_json::to_vec_pretty(&json!({
        "model": "qsl-5090-mutex3-reset-v1",
        "fsl_revision": std::process::Command::new("git")
            .args(["rev-parse", "HEAD"])
            .output()
            .ok()
            .filter(|output| output.status.success())
            .map(|output| String::from_utf8_lossy(&output.stdout).trim().to_owned())
            .unwrap_or_else(|| "unavailable".to_owned()),
        "candidates": CANDIDATES,
        "window": WINDOW,
        "walk_horizon": WALK_HORIZON,
        "coverage_horizon": COVERAGE_HORIZON,
        "reachable_edges": reachable_edges,
        "paired_observations": PAIR_SEEDS.len(),
        "serial_arm": "guided native suite, no proposals",
        "multicore_arm": "guided native suite with validated CPU proposals",
        "host_parallelism": available.get(),
        "proposal_workers_requested": workers.get(),
        "proposal_scratch_bytes": proposals.scratch_bytes,
        "proposal_return_bytes": proposals.return_bytes,
        "proposal_candidate_visits": proposals.candidate_visits,
        "warmup_seed": 0,
        "warmup_artifacts_equal": warm_parity,
        "serial_warm_median_seconds": serial_median,
        "multicore_warm_median_seconds": multicore_median,
        "multicore_over_serial_median": ratio,
        "all_multicore_proposals_admitted": all_multicore_admitted,
        "target_two_thirds_of_serial_median_met":
            ratio <= 2.0 / 3.0 && all_multicore_admitted,
        "observations": observations,
    }))
    .map_err(|error| format!("serialize NFR-150 CPU manifest: {error}"))?;
    std::fs::write(&manifest_path, manifest).map_err(|error| {
        format!(
            "write NFR-150 CPU manifest {}: {error}",
            manifest_path.display()
        )
    })?;
    println!(
        "nfr150_cpu_summary,paired_observations={},serial_warm_median_seconds={serial_median:.6},multicore_warm_median_seconds={multicore_median:.6},multicore_over_serial_median={ratio:.6},all_multicore_proposals_admitted={all_multicore_admitted},target_le_0.666667={},artifact_equal=all,manifest={}",
        PAIR_SEEDS.len(),
        ratio <= 2.0 / 3.0 && all_multicore_admitted,
        manifest_path.display(),
    );
    Ok(())
}

fn artifacts_equal(
    artifact_dir: &Path,
    first: &fsl_bench::guided_suites::NativeMeasure,
    second: &fsl_bench::guided_suites::NativeMeasure,
) -> Result<bool, String> {
    let first_bytes = std::fs::read(artifact_dir.join(&first.artifact_path)).map_err(|error| {
        format!(
            "read first NFR-150 artifact {}: {error}",
            first.artifact_path
        )
    })?;
    let second_bytes =
        std::fs::read(artifact_dir.join(&second.artifact_path)).map_err(|error| {
            format!(
                "read second NFR-150 artifact {}: {error}",
                second.artifact_path
            )
        })?;
    Ok(first_bytes == second_bytes)
}

fn measure_mutation_shrink(
    sampler: &DefinitionRef,
    artifact_dir: &std::path::Path,
) -> Result<(), String> {
    let parser = ParserContext::default();
    let world = fsl_bench::guided_suites::broken_mutex_world(&parser)
        .map_err(|error| format!("build double-entry mutation: {error}"))?;
    let bounds = fsl_bench::route::bounds(fsl_bench::world::AMPLE);
    let mut setup = fsl_bench::route::root(&bounds);
    let system = ModelSystem::new(world.simulation(), &mut setup)
        .map_err(|error| format!("prepare broken FSL model: {error:?}"))?;
    let mut found = None;
    for seed in 1..=10_000_u64 {
        let mut context = fsl_bench::route::root(&bounds);
        let Ok(trace) = sample_model(&system, 10_000, sampler, seed, 0, 17, &mut context) else {
            continue;
        };
        if double_entry_fails(&trace) {
            found = Some((seed, trace));
            break;
        }
    }
    let (seed, trace) = found.ok_or_else(|| {
        "the 10,000-seed mutant search found no replayable double-entry trace".to_owned()
    })?;
    let original_steps = trace.trace.steps.len();
    let started = std::time::Instant::now();
    let mut context = fsl_bench::route::root(&bounds);
    let minimized = shrink_model_trace(
        &system,
        &trace,
        |candidate, _| double_entry_fails(candidate),
        &mut context,
    )
    .map_err(|error| format!("native double-entry shrink failed: {error:?}"))?;
    let shrink_seconds = started.elapsed().as_secs_f64();
    if !double_entry_fails(&minimized) {
        return Err("native shrink did not preserve the replayed double-entry failure".to_owned());
    }
    let mut minimality_context = fsl_bench::route::root(&bounds);
    let minimality_check = shrink_model_trace(
        &system,
        &minimized,
        |candidate, _| double_entry_fails(candidate),
        &mut minimality_context,
    )
    .map_err(|error| format!("replay-backed minimality check failed: {error:?}"))?;
    if !double_entry_fails(&minimality_check)
        || model_trace_signature(&minimality_check) != model_trace_signature(&minimized)
    {
        return Err(
            "native shrink result was not replay-backed one-step-deletion minimal".to_owned(),
        );
    }
    let counterexample_path = artifact_dir.join("mutex3-reset-double-entry-shrunk.json");
    let counterexample = serde_json::to_vec(
        &minimized
            .trace
            .steps
            .iter()
            .map(|step| {
                serde_json::json!({
                    "operation": step.transition.operation(),
                    "ordinal": step.ordinal,
                    "target": format!("{:?}", step.key),
                })
            })
            .collect::<Vec<_>>(),
    )
    .map_err(|error| format!("serialize minimized counterexample: {error}"))?;
    std::fs::write(&counterexample_path, &counterexample).map_err(|error| {
        format!(
            "write minimized counterexample {}: {error}",
            counterexample_path.display()
        )
    })?;
    println!(
        "mutation,seed={seed},variant=enter2_without_owner_free_premise,replayed=true,original_steps={original_steps},shrunk_steps={},native_shrinker_second_pass_same_failure=true,native_shrinker_one_step_minimal=true,shrink_seconds={shrink_seconds:.6},artifact_bytes={},artifact_path={}",
        minimized.trace.steps.len(),
        counterexample.len(),
        counterexample_path.display(),
    );
    Ok(())
}

fn model_trace_signature(trace: &ModelTrace) -> Vec<(String, usize, String)> {
    trace
        .trace
        .steps
        .iter()
        .map(|step| {
            (
                step.transition.operation().to_owned(),
                step.ordinal,
                format!("{:?}", step.key),
            )
        })
        .collect()
}

fn double_entry_fails(trace: &ModelTrace) -> bool {
    trace.trace.findings.iter().any(|state| {
        state.findings.iter().any(|finding| {
            matches!(finding, ModelFinding::InvariantViolated { clause, .. } if clause == "MutualExclusion")
        })
    })
}

fn executable(variable: &str, default: &str) -> PathBuf {
    std::env::var_os(variable).map_or_else(|| PathBuf::from(default), PathBuf::from)
}

fn sha256_file(path: &Path) -> Result<String, String> {
    let output = std::process::Command::new("shasum")
        .args(["-a", "256"])
        .arg(path)
        .output()
        .map_err(|error| format!("hash retained artifact {}: {error}", path.display()))?;
    if !output.status.success() {
        return Err(format!(
            "hash retained artifact {}: {}",
            path.display(),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    String::from_utf8_lossy(&output.stdout)
        .split_whitespace()
        .next()
        .map(str::to_owned)
        .ok_or_else(|| {
            format!(
                "hash retained artifact {} emitted no digest",
                path.display()
            )
        })
}

fn median(values: &mut [f64]) -> f64 {
    values.sort_by(f64::total_cmp);
    if values.is_empty() {
        return f64::NAN;
    }
    let middle = values.len() / 2;
    if values.len().is_multiple_of(2) {
        (values[middle - 1] + values[middle]) / 2.0
    } else {
        values[middle]
    }
}

fn competitor_artifact_path(
    artifact_dir: &Path,
    tool: &str,
    run_kind: &str,
    seed: u64,
    path_count: usize,
    window: usize,
) -> PathBuf {
    artifact_dir.join(format!(
        "{tool}-{run_kind}-seed-{seed}-paths-{path_count}-window-{window}.jsonl"
    ))
}

fn print_row(
    kind: &str,
    qsl: &fsl_bench::guided_suites::NativeMeasure,
    graphwalker_steps: Option<usize>,
    graphwalker_bytes: usize,
    graphwalker_seconds: f64,
    quint_steps: Option<usize>,
    quint_bytes: usize,
    quint_seconds: f64,
    ratio: f64,
    graphwalker: Option<&fsl_bench::guided_suites::CompetitorMeasure>,
    quint: Option<&fsl_bench::guided_suites::CompetitorMeasure>,
) {
    println!(
        "{kind},{},{},{},{},{},{},{},{},{},{},{},{},{},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{},{},{},{},{},{},{},{},{:.6},{},{},{},{},{},{},{:.6},{ratio:.4},{},{},one-initial-state-trace-per-qsl-candidate",
        qsl.seed,
        qsl.candidates,
        qsl.window,
        qsl.walk_horizon,
        qsl.observed_edges,
        qsl.reachable_edges,
        qsl.observed_pairs,
        qsl.retained_paths,
        qsl.path_lengths,
        qsl.emitted_steps,
        qsl.emitted_steps,
        qsl.steps_to_95
            .map_or_else(|| "not-reached".to_owned(), |value| value.to_string()),
        qsl.artifact_bytes,
        qsl.guided_total_seconds,
        qsl.selection_seconds,
        qsl.replay_seconds,
        qsl.effects_seconds,
        qsl.output_seconds,
        qsl.elapsed_seconds,
        qsl.peak_rss_kib
            .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
        qsl.artifact_path,
        graphwalker_steps.map_or_else(|| "not-reached".to_owned(), |value| value.to_string()),
        graphwalker.map_or(0, |value| value.path_count),
        graphwalker.map_or(0, |value| value.walk_horizon),
        graphwalker.map_or_else(|| "".to_owned(), |value| value.path_lengths.clone()),
        graphwalker.map_or(0, |value| value.total_steps),
        graphwalker_bytes,
        graphwalker_seconds,
        quint_steps.map_or_else(|| "not-reached".to_owned(), |value| value.to_string()),
        quint.map_or(0, |value| value.path_count),
        quint.map_or(0, |value| value.walk_horizon),
        quint.map_or_else(|| "".to_owned(), |value| value.path_lengths.clone()),
        quint.map_or(0, |value| value.total_steps),
        quint_bytes,
        quint_seconds,
        graphwalker.map_or_else(String::new, |value| value.artifact_path.clone()),
        quint.map_or_else(String::new, |value| value.artifact_path.clone()),
    );
}

fn validate_restart_alignment(
    qsl: &fsl_bench::guided_suites::NativeMeasure,
    graphwalker: &fsl_bench::guided_suites::CompetitorMeasure,
    quint: &fsl_bench::guided_suites::CompetitorMeasure,
) -> Result<(), String> {
    for (name, competitor) in [("GraphWalker", graphwalker), ("Quint", quint)] {
        if competitor.path_count != qsl.candidates || competitor.walk_horizon != qsl.walk_horizon {
            return Err(format!(
                "{name} restart axis mismatch: paths={} horizon={} vs QSL paths={} horizon={}",
                competitor.path_count, competitor.walk_horizon, qsl.candidates, qsl.walk_horizon,
            ));
        }
        let lengths = competitor
            .path_lengths
            .split('|')
            .map(str::parse::<usize>)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|error| format!("parse {name} per-path lengths: {error}"))?;
        if lengths.len() != qsl.candidates
            || lengths.iter().any(|length| *length > qsl.walk_horizon)
        {
            return Err(format!(
                "{name} per-path lengths do not match QSL candidate count/horizon: {:?}",
                lengths
            ));
        }
    }
    let qsl_lengths = qsl
        .path_lengths
        .split('|')
        .map(str::parse::<usize>)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|error| format!("parse QSL per-path lengths: {error}"))?;
    if qsl_lengths.len() != qsl.retained_paths
        || qsl_lengths.iter().any(|length| *length > qsl.walk_horizon)
    {
        return Err(format!(
            "QSL per-path lengths do not match retained path count/horizon: {:?}",
            qsl_lengths
        ));
    }
    Ok(())
}
