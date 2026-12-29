// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare the QSL and TLC reachable-state graphs for the QSL-1907 models.
//!
//! `fsl-bench-tlc-compare matrix` runs the paired cases (two-phase commit
//! and mutex) and prints CSV rows. TLC runs in an official
//! Eclipse Temurin JRE container. The official jar is downloaded to a Rust-
//! owned temporary directory, verified by SHA256, and removed at exit.

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use filament_semantic_value::temporal::StateClauseKind;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_analyze::model_check::{check_state_graph, StateGraphItem, StateGraphRequest};
use fsl_bench::rss::peak_rss_kib;
use fsl_bench::world::{Model, Operation, World};
use fsl_cst::ParserContext;
use fsl_replay::{InvariantClause, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome};
use stateright::{Checker, Model as StaterightModel, Property};

const TLC_JAR_SHA256: &str = "660e7b331afbf57249801377f8352d12d953c838bf94e1dedd6b4c42bc6766c8";
const TLC_JAR_URL: &str =
    "https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar";
const TEMURIN_IMAGE: &str =
    "eclipse-temurin:21-jre-noble@sha256:24993b031606539deb2743c4623a63285995177fcabbf8f99378a241dddab5f7";
const SIZES: [usize; 3] = [3, 5, 7];
const SAFETY_SIZES: [usize; 2] = [12, 14];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Variant {
    Split,
    FullFrame,
    NoOp,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TlcTier {
    C1,
    Ordinary,
}

impl Variant {
    fn parse(value: &str) -> Option<Self> {
        match value {
            "split" => Some(Self::Split),
            "full-frame" => Some(Self::FullFrame),
            "no-op" => Some(Self::NoOp),
            _ => None,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Split => "split",
            Self::FullFrame => "full-frame",
            Self::NoOp => "no-op",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Family {
    TwoPhaseCommit,
    Mutex,
    Hanoi,
    ModFourRing,
}

impl Family {
    fn parse(value: &str) -> Option<Self> {
        match value {
            "two-phase-commit" => Some(Self::TwoPhaseCommit),
            "mutex" => Some(Self::Mutex),
            "hanoi" => Some(Self::Hanoi),
            "mod-four-ring" => Some(Self::ModFourRing),
            _ => None,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::TwoPhaseCommit => "two-phase-commit",
            Self::Mutex => "mutex",
            Self::Hanoi => "hanoi",
            Self::ModFourRing => "mod-four-ring",
        }
    }

    fn module_name(self) -> &'static str {
        match self {
            Self::TwoPhaseCommit => "TwoPhaseCommit",
            Self::Mutex => "Mutex",
            Self::Hanoi => "Hanoi",
            Self::ModFourRing => "ModFourRing",
        }
    }

    fn module_source(self) -> &'static str {
        match self {
            Self::TwoPhaseCommit => {
                include_str!("../../models/qsl-1907/TwoPhaseCommit.tla")
            }
            Self::Mutex => include_str!("../../models/qsl-1907/Mutex.tla"),
            Self::Hanoi => include_str!("../../models/qsl-1907/Hanoi.tla"),
            Self::ModFourRing => include_str!("../../models/qsl-1907/ModFourRing.tla"),
        }
    }

    fn invariant_name(self) -> &'static str {
        match self {
            Self::TwoPhaseCommit => "DecisionSafety",
            Self::Mutex => "MutualExclusion",
            Self::Hanoi => "HanoiInvariant",
            Self::ModFourRing => "RingInvariant",
        }
    }

    fn expected_states(self, size: usize) -> u64 {
        let size = u32::try_from(size).expect("accepted size fits u32");
        match self {
            Self::TwoPhaseCommit => 1 + 2 * 2u64.pow(size) + 3u64.pow(size),
            Self::Mutex => 2u64.pow(size) + u64::from(size) * 2u64.pow(size - 1),
            Self::Hanoi => 3u64.pow(size),
            Self::ModFourRing => 4u64.pow(size),
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct ByteAction {
    label: usize,
    successor: Vec<u8>,
}

#[derive(Clone)]
struct ByteModel {
    family: Family,
    size: usize,
}

impl StaterightModel for ByteModel {
    type State = Vec<u8>;
    type Action = ByteAction;

    fn init_states(&self) -> Vec<Self::State> {
        let fields = match self.family {
            Family::TwoPhaseCommit => self.size + 1,
            Family::Mutex => self.size + 1,
            Family::Hanoi | Family::ModFourRing => self.size,
        };
        vec![vec![0; fields]]
    }

    fn actions(&self, state: &Self::State, actions: &mut Vec<Self::Action>) {
        actions.extend(
            logical_successors(self.family, self.size, state)
                .into_iter()
                .map(|(label, successor)| ByteAction { label, successor }),
        );
    }

    fn next_state(&self, _last_state: &Self::State, action: Self::Action) -> Option<Self::State> {
        Some(action.successor)
    }

    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always("enumerate-all-states", |_, _| true)]
    }
}

#[derive(Debug)]
struct OracleMeasurement {
    states: u64,
    edges: u64,
    depth: u64,
    elapsed_secs: f64,
    peak_rss_kib: Option<u64>,
    level_buckets: usize,
    projected_multigraph_rows: usize,
    level_profile: String,
    projection_profile: String,
}

#[derive(Debug)]
struct StaterightMeasurement {
    states: u64,
    generated: u64,
    depth: u64,
    elapsed_secs: f64,
    peak_rss_kib: Option<u64>,
}

fn action_count(family: Family, size: usize) -> usize {
    match family {
        Family::TwoPhaseCommit => 3 + 3 * size,
        Family::Mutex => 3 * size,
        Family::Hanoi => 6 * size,
        Family::ModFourRing => 4 * size,
    }
}

fn logical_successors(family: Family, size: usize, state: &[u8]) -> Vec<(usize, Vec<u8>)> {
    let mut successors = Vec::new();
    match family {
        Family::TwoPhaseCommit => {
            if state.first() == Some(&0) {
                let mut next = state.to_vec();
                next[0] = 1;
                successors.push((0, next));
            }
            if state.first() == Some(&1) && state.iter().skip(1).all(|value| *value == 1) {
                let mut next = state.to_vec();
                next[0] = 2;
                successors.push((1, next));
            }
            if state.first() == Some(&1) {
                let mut next = state.to_vec();
                next[0] = 3;
                successors.push((2, next));
            }
            for participant in 0..size {
                let position = participant + 1;
                let Some(phase) = state.get(position).copied() else {
                    continue;
                };
                if state[0] == 1 && phase == 0 {
                    let mut next = state.to_vec();
                    next[position] = 1;
                    successors.push((3 + participant * 3, next));
                }
                if state[0] == 2 && phase == 1 {
                    let mut next = state.to_vec();
                    next[position] = 2;
                    successors.push((4 + participant * 3, next));
                }
                if state[0] == 3 && (phase == 0 || phase == 1) {
                    let mut next = state.to_vec();
                    next[position] = 3;
                    successors.push((5 + participant * 3, next));
                }
            }
        }
        Family::Mutex => {
            for participant in 0..size {
                let position = participant + 1;
                let Some(phase) = state.get(position).copied() else {
                    continue;
                };
                if phase == 0 {
                    let mut next = state.to_vec();
                    next[position] = 1;
                    successors.push((participant * 3, next));
                }
                if state.first() == Some(&0) && phase == 1 {
                    let mut next = state.to_vec();
                    next[0] = u8::try_from(participant + 1).unwrap_or(u8::MAX);
                    next[position] = 2;
                    successors.push((participant * 3 + 1, next));
                }
                if state.first() == Some(&u8::try_from(participant + 1).unwrap_or(u8::MAX))
                    && phase == 2
                {
                    let mut next = state.to_vec();
                    next[0] = 0;
                    next[position] = 0;
                    successors.push((participant * 3 + 2, next));
                }
            }
        }
        Family::Hanoi => {
            let mut label = 0;
            for disk in 0..size {
                let Some(source) = state.get(disk).copied() else {
                    continue;
                };
                for from in 0..3u8 {
                    for destination in 0..3u8 {
                        if from == destination {
                            continue;
                        }
                        let operation = label;
                        label += 1;
                        if source != from {
                            continue;
                        }
                        let blocked = state[..disk]
                            .iter()
                            .any(|smaller| *smaller == from || *smaller == destination);
                        if !blocked {
                            let mut next = state.to_vec();
                            next[disk] = destination;
                            successors.push((operation, next));
                        }
                    }
                }
            }
        }
        Family::ModFourRing => {
            for cell in 0..size {
                let Some(value) = state.get(cell).copied() else {
                    continue;
                };
                if value < 4 {
                    let mut next = state.to_vec();
                    next[cell] = (value + 1) % 4;
                    successors.push((cell * 4 + usize::from(value), next));
                }
            }
        }
    }
    let mut no_op = state.to_vec();
    if no_op.is_empty() {
        no_op.push(0);
    }
    successors.push((action_count(family, size), no_op));
    successors
}

fn oracle_measurement(family: Family, size: usize) -> OracleMeasurement {
    let started = Instant::now();
    let model = ByteModel { family, size };
    let mut seen = HashMap::<Vec<u8>, u64>::new();
    let mut frontier = VecDeque::<Vec<u8>>::new();
    for initial in model.init_states() {
        if seen.insert(initial.clone(), 0).is_none() {
            frontier.push_back(initial);
        }
    }
    let mut level_counts = BTreeMap::<u64, u64>::new();
    let mut projected_edges = BTreeMap::<(u64, usize, u64), u64>::new();
    let mut edges = 0_u64;
    let mut depth = 0_u64;
    while let Some(state) = frontier.pop_front() {
        let source_depth = seen.get(&state).copied().unwrap_or_default();
        *level_counts.entry(source_depth).or_default() += 1;
        depth = depth.max(source_depth);
        for (label, successor) in logical_successors(family, size, &state) {
            edges += 1;
            let candidate_depth = source_depth.saturating_add(1);
            let target_depth = match seen.get(&successor).copied() {
                Some(existing) => existing,
                None => {
                    seen.insert(successor.clone(), candidate_depth);
                    frontier.push_back(successor);
                    candidate_depth
                }
            };
            *projected_edges
                .entry((source_depth, label, target_depth))
                .or_default() += 1;
        }
    }
    let level_buckets = level_counts.len();
    let projected_multigraph_rows = projected_edges.len();
    OracleMeasurement {
        states: u64::try_from(seen.len()).unwrap_or(u64::MAX),
        edges,
        depth,
        elapsed_secs: started.elapsed().as_secs_f64(),
        peak_rss_kib: peak_rss_kib(),
        level_buckets,
        projected_multigraph_rows,
        level_profile: level_profile(&level_counts),
        projection_profile: projection_profile(&projected_edges),
    }
}

fn stateright_measurement(family: Family, size: usize) -> StaterightMeasurement {
    let started = Instant::now();
    let checker = ByteModel { family, size }
        .checker()
        .threads(1)
        .spawn_bfs()
        .join();
    StaterightMeasurement {
        states: u64::try_from(checker.unique_state_count()).unwrap_or(u64::MAX),
        generated: u64::try_from(checker.state_count()).unwrap_or(u64::MAX),
        depth: u64::try_from(checker.max_depth().saturating_sub(1)).unwrap_or(u64::MAX),
        elapsed_secs: started.elapsed().as_secs_f64(),
        peak_rss_kib: peak_rss_kib(),
    }
}

fn level_profile(levels: &BTreeMap<u64, u64>) -> String {
    levels
        .iter()
        .map(|(depth, count)| format!("{depth}={count}"))
        .collect::<Vec<_>>()
        .join(";")
}

fn projection_profile(projection: &BTreeMap<(u64, usize, u64), u64>) -> String {
    projection
        .iter()
        .map(|((from, label, to), count)| format!("{from}>{to}#step{label}={count}"))
        .collect::<Vec<_>>()
        .join(";")
}

fn graph_profiles(
    run: &fsl_analyze::model_check::StateGraphRun,
) -> Result<(String, String), String> {
    let mut levels = BTreeMap::<u64, u64>::new();
    for node in &run.graph.nodes {
        *levels.entry(node.depth).or_default() += 1;
    }
    let mut projected = BTreeMap::<(u64, usize, u64), u64>::new();
    for edge in &run.graph.edges {
        let source_depth = run
            .graph
            .nodes
            .get(edge.source.index())
            .ok_or_else(|| "QSL graph edge has no source node".to_owned())?
            .depth;
        let target_depth = run
            .graph
            .nodes
            .get(edge.target.index())
            .ok_or_else(|| "QSL graph edge has no target node".to_owned())?
            .depth;
        let transition = run
            .graph
            .transition(edge)
            .ok_or_else(|| "QSL graph edge has no transition identity".to_owned())?;
        let operation = serde_json::from_str::<serde_json::Value>(transition.operation())
            .map_err(|error| format!("decode QSL operation identity: {error}"))?;
        let operation_name = operation
            .get("node")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| format!("QSL operation identity lacks a node: {operation}"))?
            .rsplit('/')
            .next()
            .ok_or_else(|| format!("QSL operation identity has an empty node: {operation}"))?;
        let suffix = operation_name
            .strip_prefix("step")
            .ok_or_else(|| format!("unexpected QSL operation name {operation_name:?}"))?;
        let label = suffix
            .parse::<usize>()
            .map_err(|error| format!("invalid QSL operation label {operation_name:?}: {error}"))?;
        *projected
            .entry((source_depth, label, target_depth))
            .or_default() += 1;
    }
    Ok((level_profile(&levels), projection_profile(&projected)))
}

#[derive(Debug)]
struct Measurement {
    states: u64,
    edges: u64,
    no_op_edges: u64,
    elapsed_secs: f64,
    peak_rss_kib: Option<u64>,
    workers: usize,
    version: Option<String>,
    levels: String,
    projection: String,
}

impl Measurement {
    fn states_per_second(&self) -> f64 {
        self.states as f64 / self.elapsed_secs
    }
}

fn usage() -> ExitCode {
    eprintln!(
        "usage: fsl-bench-tlc-compare matrix\n\
         one case: fsl-bench-tlc-compare case <family> <3|5|7> [split|full-frame|no-op]\n\
         safety: fsl-bench-tlc-compare safety two-phase-commit <12|14>\n\
         isolated QSL safety: fsl-bench-tlc-compare safety-qsl two-phase-commit <12|14>\n\
         isolated TLC safety: fsl-bench-tlc-compare tlc-safety two-phase-commit <12|14>"
    );
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1);
    match arguments.next().as_deref() {
        Some("--qsl-child") => run_qsl_child(&mut arguments),
        Some("--oracle-child") => run_oracle_child(&mut arguments),
        Some("--stateright-child") => run_stateright_child(&mut arguments),
        Some("matrix") => run_matrix(&mut arguments),
        Some("case") => run_case(&mut arguments),
        Some("safety") => run_safety_case(&mut arguments),
        Some("safety-qsl") => run_safety_qsl_case(&mut arguments),
        Some("tlc-safety") => run_tlc_safety_case(&mut arguments),
        _ => usage(),
    }
}

fn run_matrix(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    if arguments.next().is_some() {
        return usage();
    }
    let (_jar_directory, jar) = match download_tlc_jar() {
        Ok(download) => download,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
    };
    println!("family,n,qsl_states,qsl_retained_edges,qsl_action_edges,qsl_noop_edges,qsl_wall_s,qsl_states_s,qsl_peak_rss_kib,qsl_workers,oracle_states,oracle_edges,oracle_action_edges,oracle_wall_s,oracle_states_s,oracle_peak_rss_kib,oracle_depth,oracle_level_buckets,oracle_projected_multigraph_rows,stateright_states,stateright_generated_including_initial,stateright_depth,stateright_wall_s,stateright_states_s,stateright_peak_rss_kib,tlc_ordinary_states,tlc_ordinary_successors,tlc_ordinary_wall_s,tlc_ordinary_states_s,tlc_ordinary_peak_rss_kib,tlc_ordinary_workers,tlc_c1_states,tlc_c1_successors,tlc_c1_wall_s,tlc_c1_states_s,tlc_c1_peak_rss_kib,tlc_c1_workers,tlc_version,tlc_jvm_image,tlc_ordinary_options,tlc_c1_options,expected_states,counts_match,action_edges_match,oracle_level_match,oracle_multigraph_match,stateright_match,tlc_tiers_match");
    let mut failed = false;
    for family in [
        Family::TwoPhaseCommit,
        Family::Mutex,
        Family::Hanoi,
        Family::ModFourRing,
    ] {
        for size in SIZES {
            if let Err(error) = run_pair(family, size, &jar) {
                eprintln!("{error}");
                failed = true;
            }
        }
    }
    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn run_case(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    let Some(family) = arguments.next().as_deref().and_then(Family::parse) else {
        return usage();
    };
    let Some(size) = arguments
        .next()
        .and_then(|value| value.parse::<usize>().ok())
    else {
        return usage();
    };
    let variant = match arguments.next() {
        Some(value) => match Variant::parse(&value) {
            Some(variant) => variant,
            None => return usage(),
        },
        None => Variant::Split,
    };
    if arguments.next().is_some() {
        return usage();
    }
    if !SIZES.contains(&size) {
        return usage();
    }
    if variant != Variant::Split {
        return match check_qsl(family, size, variant) {
            Ok(measurement) => {
                println!(
                    "variant,n,qsl_states,qsl_retained_edges,qsl_action_edges,qsl_noop_edges,qsl_wall_s,qsl_end_to_end_states_s,qsl_peak_rss_kib,qsl_workers"
                );
                println!(
                    "{},{size},{},{},{},{},{:.3},{:.3},{},{}",
                    variant.label(),
                    measurement.states,
                    measurement.edges,
                    measurement.edges - measurement.no_op_edges,
                    measurement.no_op_edges,
                    measurement.elapsed_secs,
                    measurement.states_per_second(),
                    measurement
                        .peak_rss_kib
                        .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
                    measurement.workers
                );
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("{} variant failed: {error}", variant.label());
                ExitCode::FAILURE
            }
        };
    }
    let (_jar_directory, jar) = match download_tlc_jar() {
        Ok(download) => download,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
    };
    match run_pair(family, size, &jar) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

fn run_safety_case(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    let Some(Family::TwoPhaseCommit) = arguments.next().as_deref().and_then(Family::parse) else {
        return usage();
    };
    let Some(size) = arguments
        .next()
        .and_then(|value| value.parse::<usize>().ok())
    else {
        return usage();
    };
    if arguments.next().is_some() || !SAFETY_SIZES.contains(&size) {
        return usage();
    }
    let (_jar_directory, jar) = match download_tlc_jar() {
        Ok(download) => download,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
    };
    match run_safety_pair(size, &jar) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

fn run_safety_qsl_case(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    let Some(Family::TwoPhaseCommit) = arguments.next().as_deref().and_then(Family::parse) else {
        return usage();
    };
    let Some(size) = arguments
        .next()
        .and_then(|value| value.parse::<usize>().ok())
    else {
        return usage();
    };
    if arguments.next().is_some() || !SAFETY_SIZES.contains(&size) {
        return usage();
    }
    match check_safety(Family::TwoPhaseCommit, size) {
        Ok(measurement) => {
            println!(
                "family,n,states,retained_edges,action_edges,wall_s,states_s,peak_rss_kib,workers",
            );
            println!(
                "two-phase-commit-safety,{size},{},{},{},{:.3},{:.3},{},{}",
                measurement.states,
                measurement.edges,
                measurement.edges.saturating_sub(measurement.no_op_edges),
                measurement.elapsed_secs,
                measurement.states_per_second(),
                measurement
                    .peak_rss_kib
                    .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
                measurement.workers,
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("QSL safety({size}) failed: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run_tlc_safety_case(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    let Some(Family::TwoPhaseCommit) = arguments.next().as_deref().and_then(Family::parse) else {
        return usage();
    };
    let Some(size) = arguments
        .next()
        .and_then(|value| value.parse::<usize>().ok())
    else {
        return usage();
    };
    if arguments.next().is_some() || !SAFETY_SIZES.contains(&size) {
        return usage();
    }
    let (_jar_directory, jar) = match download_tlc_jar() {
        Ok(download) => download,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
    };
    match run_tlc_safety_pair(size, &jar) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("TLC safety({size}) failed: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run_tlc_safety_pair(size: usize, jar: &Path) -> Result<(), String> {
    eprintln!("stage=tlc_safety_start n={size} mode=ordinary workers=1");
    let ordinary = run_tlc(Family::TwoPhaseCommit, size, jar, TlcTier::Ordinary)?;
    eprintln!(
        "stage=tlc_safety_done n={size} mode=ordinary states={} successors={} wall_s={:.3}",
        ordinary.states, ordinary.edges, ordinary.elapsed_secs
    );
    eprintln!("stage=tlc_safety_start n={size} mode=c1 workers=1");
    let c1 = run_tlc(Family::TwoPhaseCommit, size, jar, TlcTier::C1)?;
    eprintln!(
        "stage=tlc_safety_done n={size} mode=c1 states={} successors={} wall_s={:.3}",
        c1.states, c1.edges, c1.elapsed_secs
    );
    let matches = ordinary.states == c1.states && ordinary.edges == c1.edges;
    println!(
        "family,n,tool,states,successors,wall_s,states_s,peak_rss_kib,workers,tlc_version,jvm_image,options"
    );
    for (mode, measurement, options) in [
        (
            "ordinary",
            &ordinary,
            "default-tiered;-workers=1;-deadlock;-cleanup",
        ),
        (
            "c1",
            &c1,
            "-XX:TieredStopAtLevel=1;-workers=1;-deadlock;-cleanup",
        ),
    ] {
        println!(
            "two-phase-commit-safety,{size},{mode},{},{},{:.3},{:.3},{},1,{},{},{}",
            measurement.states,
            measurement.edges,
            measurement.elapsed_secs,
            measurement.states_per_second(),
            measurement
                .peak_rss_kib
                .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
            measurement.version.as_deref().unwrap_or("unknown"),
            TEMURIN_IMAGE,
            options,
        );
    }
    if matches {
        Ok(())
    } else {
        Err(format!(
            "TLC ordinary/C1 mismatch: ordinary {} states/{} successors, C1 {} states/{} successors",
            ordinary.states, ordinary.edges, c1.states, c1.edges
        ))
    }
}

fn run_safety_pair(size: usize, jar: &Path) -> Result<(), String> {
    eprintln!("stage=qsl_safety_start n={size} workers=1");
    let qsl = check_safety(Family::TwoPhaseCommit, size)?;
    eprintln!(
        "stage=qsl_safety_done n={size} states={} edges={} wall_s={:.3}",
        qsl.states, qsl.edges, qsl.elapsed_secs
    );
    eprintln!("stage=tlc_start n={size} workers=1 mode=ordinary");
    let tlc = run_tlc(Family::TwoPhaseCommit, size, jar, TlcTier::Ordinary)?;
    eprintln!(
        "stage=tlc_done n={size} states={} successors={} wall_s={:.3}",
        tlc.states, tlc.edges, tlc.elapsed_secs
    );
    let expected = Family::TwoPhaseCommit.expected_states(size);
    let qsl_action_edges = qsl
        .edges
        .checked_sub(qsl.no_op_edges)
        .ok_or_else(|| "QSL safety no-op edges exceed all edges".to_owned())?;
    let counts_match = qsl.states == tlc.states && qsl.states == expected;
    let action_edges_match = qsl_action_edges == tlc.edges;
    println!(
        "two-phase-commit-safety,{size},{},{},{qsl_action_edges},{},{:.3},{:.3},{},{},{},{},{:.3},{:.3},{},{},{},{expected},{counts_match},{action_edges_match}",
        qsl.states,
        qsl.edges,
        qsl.no_op_edges,
        qsl.elapsed_secs,
        qsl.states_per_second(),
        qsl.peak_rss_kib
            .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
        qsl.workers,
        tlc.states,
        tlc.edges,
        tlc.elapsed_secs,
        tlc.states_per_second(),
        tlc.peak_rss_kib
            .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
        tlc.workers,
        tlc.version.as_deref().unwrap_or("unknown"),
    );
    if counts_match && action_edges_match {
        Ok(())
    } else {
        Err(format!(
            "two-phase-commit safety({size}) mismatch: QSL states {}, TLC states {}, expected {expected}; QSL action edges {qsl_action_edges}, TLC successors {}",
            qsl.states, tlc.states, tlc.edges
        ))
    }
}

fn run_pair(family: Family, size: usize, jar: &Path) -> Result<(), String> {
    let executable =
        std::env::current_exe().map_err(|error| format!("current executable: {error}"))?;
    let qsl_output = Command::new(executable)
        .arg("--qsl-child")
        .arg(family.label())
        .arg(size.to_string())
        .output()
        .map_err(|error| format!("start QSL case: {error}"))?;
    if !qsl_output.status.success() {
        return Err(format!(
            "QSL case failed: {}",
            String::from_utf8_lossy(&qsl_output.stderr)
        ));
    }
    let qsl = parse_qsl_measurement(&qsl_output.stdout)?;
    let oracle = run_oracle_child_process(family, size)?;
    let stateright = run_stateright_child_process(family, size)?;
    let tlc = run_tlc(family, size, jar, TlcTier::Ordinary)?;
    let tlc_c1 = run_tlc(family, size, jar, TlcTier::C1)?;
    let expected = family.expected_states(size);
    let qsl_action_edges = qsl
        .edges
        .checked_sub(qsl.no_op_edges)
        .ok_or_else(|| "QSL no-op edge count exceeds retained edges".to_owned())?;
    let matches = qsl.states == tlc.states && qsl.states == expected;
    let action_edges_match = qsl_action_edges == tlc.edges;
    let oracle_action_edges = oracle
        .edges
        .checked_sub(oracle.states)
        .ok_or_else(|| "oracle no-op edges exceed total edges".to_owned())?;
    let level_match = qsl.levels == oracle.level_profile;
    let projection_match = qsl.projection == oracle.projection_profile;
    let oracle_match = qsl.states == oracle.states
        && qsl_action_edges == oracle_action_edges
        && level_match
        && projection_match;
    let stateright_match = stateright.states == oracle.states
        && stateright.generated.saturating_sub(1) == oracle.edges
        && stateright.depth == oracle.depth;
    let tlc_tiers_match = tlc.states == tlc_c1.states && tlc.edges == tlc_c1.edges;
    let columns = [
        family.label().to_owned(),
        size.to_string(),
        qsl.states.to_string(),
        qsl.edges.to_string(),
        qsl_action_edges.to_string(),
        qsl.no_op_edges.to_string(),
        format!("{:.3}", qsl.elapsed_secs),
        format!("{:.3}", qsl.states_per_second()),
        qsl.peak_rss_kib
            .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
        qsl.workers.to_string(),
        oracle.states.to_string(),
        oracle.edges.to_string(),
        oracle_action_edges.to_string(),
        format!("{:.3}", oracle.elapsed_secs),
        format!("{:.3}", oracle.states as f64 / oracle.elapsed_secs),
        oracle
            .peak_rss_kib
            .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
        oracle.depth.to_string(),
        oracle.level_buckets.to_string(),
        oracle.projected_multigraph_rows.to_string(),
        stateright.states.to_string(),
        stateright.generated.to_string(),
        stateright.depth.to_string(),
        format!("{:.3}", stateright.elapsed_secs),
        format!("{:.3}", stateright.states as f64 / stateright.elapsed_secs),
        stateright
            .peak_rss_kib
            .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
        tlc.states.to_string(),
        tlc.edges.to_string(),
        format!("{:.3}", tlc.elapsed_secs),
        format!("{:.3}", tlc.states_per_second()),
        tlc.peak_rss_kib
            .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
        tlc.workers.to_string(),
        tlc_c1.states.to_string(),
        tlc_c1.edges.to_string(),
        format!("{:.3}", tlc_c1.elapsed_secs),
        format!("{:.3}", tlc_c1.states_per_second()),
        tlc_c1
            .peak_rss_kib
            .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
        tlc_c1.workers.to_string(),
        tlc.version.as_deref().unwrap_or("unknown").to_owned(),
        TEMURIN_IMAGE.to_owned(),
        "default-tiered;-workers=1;-deadlock;-cleanup".to_owned(),
        "-XX:TieredStopAtLevel=1;-workers=1;-deadlock;-cleanup".to_owned(),
        expected.to_string(),
        matches.to_string(),
        action_edges_match.to_string(),
        level_match.to_string(),
        projection_match.to_string(),
        stateright_match.to_string(),
        tlc_tiers_match.to_string(),
    ];
    println!("{}", columns.join(","));
    if matches && action_edges_match && oracle_match && stateright_match && tlc_tiers_match {
        Ok(())
    } else {
        Err(format!(
            "{}({size}) mismatch: QSL states {}, TLC states {}, expected {expected}; QSL action edges {qsl_action_edges}, TLC successors {}; oracle_match={oracle_match}, stateright_match={stateright_match}, tlc_tiers_match={tlc_tiers_match}",
            family.label(),
            qsl.states,
            tlc.states,
            tlc.edges
        ))
    }
}

fn run_qsl_child(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    let Some(family) = arguments.next().as_deref().and_then(Family::parse) else {
        return usage();
    };
    let Some(size) = arguments
        .next()
        .and_then(|value| value.parse::<usize>().ok())
    else {
        return usage();
    };
    let variant = match arguments.next() {
        Some(value) => match Variant::parse(&value) {
            Some(variant) => variant,
            None => return usage(),
        },
        None => Variant::Split,
    };
    if arguments.next().is_some() || !SIZES.contains(&size) {
        return usage();
    }
    match check_qsl(family, size, variant) {
        Ok(measurement) => {
            println!(
                "{} {} {} {} {} {:.9} {} {} {} {}",
                family.label(),
                size,
                measurement.states,
                measurement.edges,
                measurement.no_op_edges,
                measurement.elapsed_secs,
                measurement
                    .peak_rss_kib
                    .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
                measurement.workers,
                measurement.levels,
                measurement.projection,
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

fn run_oracle_child(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    let Some(family) = arguments.next().as_deref().and_then(Family::parse) else {
        return usage();
    };
    let Some(size) = arguments
        .next()
        .and_then(|value| value.parse::<usize>().ok())
    else {
        return usage();
    };
    if arguments.next().is_some() || !SIZES.contains(&size) {
        return usage();
    }
    let measurement = oracle_measurement(family, size);
    println!(
        "{} {} {} {} {} {:.9} {} {} {} {} {}",
        family.label(),
        size,
        measurement.states,
        measurement.edges,
        measurement.depth,
        measurement.elapsed_secs,
        measurement
            .peak_rss_kib
            .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
        measurement.level_buckets,
        measurement.projected_multigraph_rows,
        measurement.level_profile,
        measurement.projection_profile,
    );
    ExitCode::SUCCESS
}

fn run_oracle_child_process(family: Family, size: usize) -> Result<OracleMeasurement, String> {
    let executable =
        std::env::current_exe().map_err(|error| format!("current executable: {error}"))?;
    let output = Command::new(executable)
        .arg("--oracle-child")
        .arg(family.label())
        .arg(size.to_string())
        .output()
        .map_err(|error| format!("start byte-vector oracle: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "byte-vector oracle failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let output = String::from_utf8(output.stdout)
        .map_err(|error| format!("byte-vector oracle output: {error}"))?;
    let mut fields = output.split_whitespace();
    let _family = fields
        .next()
        .ok_or_else(|| "missing byte-vector oracle family".to_owned())?;
    let _size = fields
        .next()
        .ok_or_else(|| "missing byte-vector oracle size".to_owned())?;
    Ok(OracleMeasurement {
        states: parse_u64(fields.next(), "byte-vector oracle states")?,
        edges: parse_u64(fields.next(), "byte-vector oracle edges")?,
        depth: parse_u64(fields.next(), "byte-vector oracle depth")?,
        elapsed_secs: parse_f64(fields.next(), "byte-vector oracle elapsed seconds")?,
        peak_rss_kib: parse_optional_u64(fields.next(), "byte-vector oracle peak RSS")?,
        level_buckets: parse_usize(fields.next(), "byte-vector oracle level buckets")?,
        projected_multigraph_rows: parse_usize(
            fields.next(),
            "byte-vector oracle projected multigraph rows",
        )?,
        level_profile: fields
            .next()
            .ok_or_else(|| "missing byte-vector oracle level profile".to_owned())?
            .to_owned(),
        projection_profile: fields
            .next()
            .ok_or_else(|| "missing byte-vector oracle projection profile".to_owned())?
            .to_owned(),
    })
}

fn run_stateright_child(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    let Some(family) = arguments.next().as_deref().and_then(Family::parse) else {
        return usage();
    };
    let Some(size) = arguments
        .next()
        .and_then(|value| value.parse::<usize>().ok())
    else {
        return usage();
    };
    if arguments.next().is_some() || !SIZES.contains(&size) {
        return usage();
    }
    let measurement = stateright_measurement(family, size);
    println!(
        "{} {} {} {} {} {:.9} {}",
        family.label(),
        size,
        measurement.states,
        measurement.generated,
        measurement.depth,
        measurement.elapsed_secs,
        measurement
            .peak_rss_kib
            .map_or_else(|| "unavailable".to_owned(), |value| value.to_string()),
    );
    ExitCode::SUCCESS
}

fn run_stateright_child_process(
    family: Family,
    size: usize,
) -> Result<StaterightMeasurement, String> {
    let executable =
        std::env::current_exe().map_err(|error| format!("current executable: {error}"))?;
    let output = Command::new(executable)
        .arg("--stateright-child")
        .arg(family.label())
        .arg(size.to_string())
        .output()
        .map_err(|error| format!("start Stateright control: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "Stateright control failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let output = String::from_utf8(output.stdout)
        .map_err(|error| format!("Stateright control output: {error}"))?;
    let mut fields = output.split_whitespace();
    let _family = fields
        .next()
        .ok_or_else(|| "missing Stateright family".to_owned())?;
    let _size = fields
        .next()
        .ok_or_else(|| "missing Stateright size".to_owned())?;
    Ok(StaterightMeasurement {
        states: parse_u64(fields.next(), "Stateright unique states")?,
        generated: parse_u64(fields.next(), "Stateright generated states")?,
        depth: parse_u64(fields.next(), "Stateright depth")?,
        elapsed_secs: parse_f64(fields.next(), "Stateright wall seconds")?,
        peak_rss_kib: parse_optional_u64(fields.next(), "Stateright peak RSS")?,
    })
}

fn parse_qsl_measurement(output: &[u8]) -> Result<Measurement, String> {
    let output =
        String::from_utf8(output.to_vec()).map_err(|error| format!("QSL output: {error}"))?;
    let mut fields = output.split_whitespace();
    let _family = fields
        .next()
        .ok_or_else(|| "missing QSL family".to_owned())?;
    let _size = fields.next().ok_or_else(|| "missing QSL size".to_owned())?;
    let states = parse_u64(fields.next(), "QSL states")?;
    let edges = parse_u64(fields.next(), "QSL edges")?;
    let no_op_edges = parse_u64(fields.next(), "QSL no-op edges")?;
    let elapsed_secs = parse_f64(fields.next(), "QSL elapsed seconds")?;
    let peak_rss_kib = parse_optional_u64(fields.next(), "QSL peak RSS")?;
    let workers = parse_usize(fields.next(), "QSL workers")?;
    let levels = fields
        .next()
        .ok_or_else(|| "missing QSL level profile".to_owned())?
        .to_owned();
    let projection = fields
        .next()
        .ok_or_else(|| "missing QSL projection profile".to_owned())?
        .to_owned();
    Ok(Measurement {
        states,
        edges,
        no_op_edges,
        elapsed_secs,
        peak_rss_kib,
        workers,
        version: None,
        levels,
        projection,
    })
}

fn check_qsl(family: Family, size: usize, variant: Variant) -> Result<Measurement, String> {
    let started = Instant::now();
    let model = fixture(family, size, variant);
    let parser = ParserContext::new();
    let world = World::build_with_context(&model, &parser)
        .map_err(|error| format!("QSL fixture: {error}"))?;
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .first()
        .ok_or_else(|| "QSL fixture lacks a state-graph claim".to_owned())?;
    let limits = ModelCheckLimits {
        witness_samples: 0,
        ..ModelCheckLimits::default()
    };
    let bounds = fsl_bench::route::bounds(fsl_bench::world::AMPLE);
    let mut context = fsl_bench::route::root(&bounds);
    let run = check_state_graph(
        StateGraphRequest {
            subject: world.subject(),
            temporal_clock_selections: Vec::new(),
            items: vec![StateGraphItem::new(claim)],
            reductions: Default::default(),
            deadlock_freedom: false,
            max_depth: None,
            limits,
            workers: 1,
            seed: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            retained: None,
        },
        &mut context,
    )
    .map_err(|error| format!("QSL model check: {error:?}"))?;
    let elapsed_secs = started.elapsed().as_secs_f64();
    if !run.graph.open.is_empty() {
        return Err("QSL state graph did not fully expand".to_owned());
    }
    let no_op_edges = run.graph.stats.nodes;
    if run.graph.stats.edges < no_op_edges {
        return Err("QSL graph is missing an explicit no-op edge for a state".to_owned());
    }
    let (levels, projection) = graph_profiles(&run)?;
    Ok(Measurement {
        states: run.graph.stats.nodes,
        edges: run.graph.stats.edges,
        no_op_edges,
        elapsed_secs,
        peak_rss_kib: peak_rss_kib(),
        workers: 1,
        version: None,
        levels,
        projection,
    })
}

fn check_safety(family: Family, size: usize) -> Result<Measurement, String> {
    let started = Instant::now();
    let model = fixture(family, size, Variant::Split);
    let parser = ParserContext::new();
    let world = World::build_with_context(&model, &parser)
        .map_err(|error| format!("QSL safety fixture: {error}"))?;
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.kind() == StateClauseKind::Invariant)
        .ok_or_else(|| "QSL safety fixture lacks an invariant clause".to_owned())?;
    let limits = ModelCheckLimits {
        witness_samples: 0,
        ..ModelCheckLimits::default()
    };
    let bounds = fsl_bench::route::bounds(fsl_bench::world::AMPLE);
    let mut context = fsl_bench::route::root(&bounds);
    let outcome = check_model(
        ModelCheckRequest {
            workers: 1,
            temporal_clock_selections: &[],
            subject: world.subject(),
            item: ModelCheckItem::Invariant {
                clause: InvariantClause::of(invariant),
            },
            max_depth: None,
            limits,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            reductions: Default::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut context,
    )
    .map_err(|error| format!("QSL safety check: {error:?}"))?;
    let (states, edges) = match outcome {
        ModelCheckOutcome::Holds { stats, .. } => (stats.product_states, stats.product_edges),
        other => return Err(format!("QSL safety check did not hold: {other:?}")),
    };
    let elapsed_secs = started.elapsed().as_secs_f64();
    let no_op_edges = states;
    if edges < no_op_edges {
        return Err("QSL safety graph is missing an explicit no-op edge".to_owned());
    }
    Ok(Measurement {
        states,
        edges,
        no_op_edges,
        elapsed_secs,
        peak_rss_kib: peak_rss_kib(),
        workers: 1,
        version: None,
        levels: String::new(),
        projection: String::new(),
    })
}

fn fixture(family: Family, size: usize, variant: Variant) -> Model {
    let package = format!("bench/qsl1907-{}", family.label());
    let mut fields = Vec::<(String, String)>::new();
    let mut initial = Vec::<(String, i64)>::new();
    let mut transitions = Vec::<(String, Vec<String>)>::new();
    let mut integer_types = Vec::new();
    match family {
        Family::TwoPhaseCommit => {
            integer_types.push(("Phase".to_owned(), 0, 3));
            fields.push(("coordinator".to_owned(), format!("ix://{package}/Phase")));
            initial.push(("coordinator".to_owned(), 0));
            for participant in 0..size {
                let field = format!("participant{participant}");
                fields.push((field.clone(), format!("ix://{package}/Phase")));
                initial.push((field, 0));
            }
            transitions.push(action(
                &["pre(self.coordinator) = 0".to_owned()],
                &[("coordinator", 1)],
            ));
            let all_ready = (0..size)
                .map(|participant| format!("pre(self.participant{participant}) = 1"))
                .collect::<Vec<_>>()
                .join(" and ");
            transitions.push(action(
                &[format!("pre(self.coordinator) = 1 and ({all_ready})")],
                &[("coordinator", 2)],
            ));
            transitions.push(action(
                &["pre(self.coordinator) = 1".to_owned()],
                &[("coordinator", 3)],
            ));
            for participant in 0..size {
                let field = format!("participant{participant}");
                transitions.push(action(
                    &[
                        "pre(self.coordinator) = 1".to_owned(),
                        format!("pre(self.{field}) = 0"),
                    ],
                    &[(field.as_str(), 1)],
                ));
                transitions.push(action(
                    &[
                        "pre(self.coordinator) = 2".to_owned(),
                        format!("pre(self.{field}) = 1"),
                    ],
                    &[(field.as_str(), 2)],
                ));
                transitions.push(action(
                    &[
                        "pre(self.coordinator) = 3".to_owned(),
                        format!("(pre(self.{field}) = 0 or pre(self.{field}) = 1)"),
                    ],
                    &[(field.as_str(), 3)],
                ));
            }
        }
        Family::Mutex => {
            integer_types.push((
                "Owner".to_owned(),
                0,
                i64::try_from(size).expect("small model size"),
            ));
            integer_types.push(("Phase".to_owned(), 0, 2));
            fields.push(("owner".to_owned(), format!("ix://{package}/Owner")));
            initial.push(("owner".to_owned(), 0));
            for participant in 0..size {
                let field = format!("participant{participant}");
                fields.push((field.clone(), format!("ix://{package}/Phase")));
                initial.push((field, 0));
            }
            for participant in 0..size {
                let field = format!("participant{participant}");
                transitions.push(action(
                    &[format!("pre(self.{field}) = 0")],
                    &[(field.as_str(), 1)],
                ));
                transitions.push(action(
                    &[
                        "pre(self.owner) = 0".to_owned(),
                        format!("pre(self.{field}) = 1"),
                    ],
                    &[
                        (
                            "owner",
                            i64::try_from(participant + 1).expect("small model size"),
                        ),
                        (field.as_str(), 2),
                    ],
                ));
                transitions.push(action(
                    &[
                        format!("pre(self.owner) = {}", participant + 1),
                        format!("pre(self.{field}) = 2"),
                    ],
                    &[("owner", 0), (field.as_str(), 0)],
                ));
            }
        }
        Family::Hanoi => {
            integer_types.push(("Peg".to_owned(), 0, 2));
            for disk in 0..size {
                let field = format!("disk{disk}");
                fields.push((field.clone(), format!("ix://{package}/Peg")));
                initial.push((field, 0));
            }
            for disk in 0..size {
                let field = format!("disk{disk}");
                for source in 0..3 {
                    for destination in 0..3 {
                        if source == destination {
                            continue;
                        }
                        let mut preconditions = vec![format!("pre(self.{field}) = {source}")];
                        for smaller in 0..disk {
                            let smaller_field = format!("disk{smaller}");
                            preconditions.push(format!(
                                "pre(self.{smaller_field}) != {source} and pre(self.{smaller_field}) != {destination}"
                            ));
                        }
                        transitions.push(action(
                            &preconditions,
                            &[(field.as_str(), i64::from(destination))],
                        ));
                    }
                }
            }
        }
        Family::ModFourRing => {
            integer_types.push(("Value".to_owned(), 0, 3));
            for cell in 0..size {
                let field = format!("cell{cell}");
                fields.push((field.clone(), format!("ix://{package}/Value")));
                initial.push((field, 0));
            }
            for cell in 0..size {
                let field = format!("cell{cell}");
                for value in 0..4 {
                    transitions.push(action(
                        &[format!("pre(self.{field}) = {value}")],
                        &[(field.as_str(), (value + 1) % 4)],
                    ));
                }
            }
        }
    }
    let mut operations = Vec::with_capacity(transitions.len() + 1);
    let mut clauses = Vec::with_capacity(transitions.len() + 2);
    let field_names: Vec<String> = fields.iter().map(|(name, _)| name.clone()).collect();
    match variant {
        Variant::Split => {
            // Keep each assignment action separate. A disjunction inside one
            // operation forms a Cartesian candidate product before it can
            // reject all but one branch at each state.
            for (index, (transition, modifies)) in transitions.into_iter().enumerate() {
                let name = format!("step{index}");
                operations.push(Operation {
                    name: name.clone(),
                    parameters: Vec::new(),
                    modifies,
                });
                clauses.push(format!(
                    "post Step{index} using v on M::System::{name} {{ {transition} }}"
                ));
            }
        }
        Variant::FullFrame => {
            let relation = transitions
                .iter()
                .map(|transition| full_frame_action(transition, &field_names))
                .collect::<Vec<_>>()
                .join(" or ");
            operations.push(Operation {
                name: "step".to_owned(),
                parameters: Vec::new(),
                modifies: field_names.clone(),
            });
            clauses.push(format!(
                "post Step using v on M::System::step {{ {relation} }}"
            ));
        }
        Variant::NoOp => {}
    }
    // Keep the historical no-op as its own labeled operation so graph closure
    // and interpreter-order controls can report its contribution separately.
    let noop_name = format!("step{}", operations.len());
    operations.push(Operation {
        name: noop_name.clone(),
        parameters: Vec::new(),
        modifies: Vec::new(),
    });
    clauses.push(format!(
        "post NoOp using v on M::System::{noop_name} {{ {} }}",
        action(&[], &[]).0
    ));
    let mut type_checks = fields
        .iter()
        .map(|(field, field_type)| {
            let type_name = field_type.rsplit('/').next().unwrap_or_default();
            let (_, minimum, maximum) = integer_types
                .iter()
                .find(|(name, _, _)| name == type_name)
                .expect("every generated field refers to a declared integer type");
            format!("self.{field} >= {minimum} and self.{field} <= {maximum}")
        })
        .collect::<Vec<_>>();
    if family == Family::TwoPhaseCommit {
        for participant in 0..size {
            type_checks.push(format!(
                "(self.participant{participant} != 2 or self.coordinator = 2)"
            ));
            type_checks.push(format!(
                "(self.participant{participant} != 3 or self.coordinator = 3)"
            ));
        }
    }
    let type_checks = type_checks.join(" and ");
    clauses.push(format!(
        "invariant TypeSafety using v on M::System at current {{ {type_checks} }}"
    ));
    clauses.push("possible Reachable using v over (system: M::System) { true }".to_owned());
    let body = format!("{}\n", clauses.join("\n"));
    Model {
        package,
        object: "System".to_owned(),
        population: "systems".to_owned(),
        symmetric: false,
        integers: integer_types,
        fields,
        operations,
        profiles: String::new(),
        body,
        objects: vec![("system".to_owned(), initial)],
        unrelated: 0,
    }
}

fn action(preconditions: &[String], changes: &[(&str, i64)]) -> (String, Vec<String>) {
    let mut terms = preconditions.to_vec();
    let mut modifies = Vec::with_capacity(changes.len());
    for (variable, value) in changes {
        terms.push(format!("self.{variable} = {value}"));
        modifies.push((*variable).to_owned());
    }
    let expression = if terms.is_empty() {
        "true".to_owned()
    } else {
        format!("({})", terms.join(" and "))
    };
    (expression, modifies)
}

fn full_frame_action(transition: &(String, Vec<String>), fields: &[String]) -> String {
    let mut terms = vec![transition.0.clone()];
    for field in fields {
        if !transition.1.contains(field) {
            terms.push(format!("self.{field} = pre(self.{field})"));
        }
    }
    format!("({})", terms.join(" and "))
}

fn run_tlc(family: Family, size: usize, jar: &Path, tier: TlcTier) -> Result<Measurement, String> {
    let jar = fs::canonicalize(jar).map_err(|error| format!("resolve TLC jar: {error}"))?;
    let timer = Path::new("/usr/bin/time");
    if !timer.is_file() {
        return Err("GNU time is required at /usr/bin/time to measure TLC peak RSS".to_owned());
    }
    let directory =
        tempfile::tempdir().map_err(|error| format!("create TLC work directory: {error}"))?;
    let module_name = family.module_name();
    let module_path = directory.path().join(format!("{module_name}.tla"));
    let config_path = directory.path().join(format!("{module_name}.cfg"));
    fs::write(&module_path, family.module_source())
        .map_err(|error| format!("write TLA module: {error}"))?;
    fs::write(
        &config_path,
        format!(
            "SPECIFICATION Spec\nCONSTANT N = {size}\nINVARIANT TypeOK\nINVARIANT {}\n",
            family.invariant_name()
        ),
    )
    .map_err(|error| format!("write TLC config: {error}"))?;
    let mut command = Command::new("docker");
    command
        .args([
            OsStr::new("run"),
            OsStr::new("--rm"),
            OsStr::new("--network=none"),
        ])
        .arg("--mount")
        .arg(format!(
            "type=bind,src={},dst=/tlc/tla2tools.jar,readonly",
            jar.display()
        ))
        .arg("--mount")
        .arg(format!(
            "type=bind,src={},dst=/spec,readonly",
            directory.path().display()
        ))
        .arg("--mount")
        .arg("type=bind,src=/usr/bin/time,dst=/usr/bin/time,readonly")
        .args([
            OsStr::new("--workdir"),
            OsStr::new("/tmp"),
            OsStr::new("--entrypoint"),
            OsStr::new("/usr/bin/time"),
            OsStr::new(TEMURIN_IMAGE),
        ])
        .args([
            OsStr::new("-f"),
            OsStr::new("peak_rss_kib=%M elapsed_s=%e"),
            OsStr::new("java"),
        ]);
    if tier == TlcTier::C1 {
        command.arg("-XX:TieredStopAtLevel=1");
    }
    let output = command
        .args([
            OsStr::new("-jar"),
            OsStr::new("/tlc/tla2tools.jar"),
            OsStr::new("-workers"),
            OsStr::new("1"),
            // Terminal model states are expected in these finite benchmark
            // graphs; avoid TLC's deadlock trace writer targeting read-only
            // `/spec` in the container.
            OsStr::new("-deadlock"),
            OsStr::new("-metadir"),
            OsStr::new("/tmp/states"),
            OsStr::new("-cleanup"),
            OsStr::new("-config"),
        ])
        .arg(format!("/spec/{module_name}.cfg"))
        .arg(format!("/spec/{module_name}.tla"))
        .output()
        .map_err(|error| format!("start containerized TLC: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "TLC failed with {}\nstdout:\n{}\nstderr:\n{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let (states, successors, elapsed_secs, peak_rss_kib, version) =
        parse_tlc_measurement(&output.stdout, &output.stderr)?;
    Ok(Measurement {
        states,
        edges: successors,
        no_op_edges: 0,
        elapsed_secs,
        peak_rss_kib,
        workers: 1,
        version: Some(version),
        levels: String::new(),
        projection: String::new(),
    })
}

fn download_tlc_jar() -> Result<(tempfile::TempDir, PathBuf), String> {
    let directory =
        tempfile::tempdir().map_err(|error| format!("create TLC jar directory: {error}"))?;
    let jar = directory.path().join("tla2tools.jar");
    let output = Command::new("curl")
        .args([
            OsStr::new("--fail"),
            OsStr::new("--location"),
            OsStr::new("--silent"),
            OsStr::new("--show-error"),
            OsStr::new("--output"),
        ])
        .arg(&jar)
        .arg(TLC_JAR_URL)
        .output()
        .map_err(|error| format!("start curl for official TLC jar: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "download official TLC jar failed with {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    verify_jar(&jar)?;
    Ok((directory, jar))
}

fn verify_jar(jar: &Path) -> Result<(), String> {
    let output = Command::new("sha256sum")
        .arg(jar)
        .output()
        .map_err(|error| format!("start sha256sum: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "sha256sum failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let digest = String::from_utf8_lossy(&output.stdout)
        .split_whitespace()
        .next()
        .unwrap_or_default()
        .to_owned();
    if digest != TLC_JAR_SHA256 {
        return Err(format!(
            "TLC jar SHA256 mismatch: expected {TLC_JAR_SHA256}, got {digest}"
        ));
    }
    Ok(())
}

fn parse_tlc_measurement(
    stdout: &[u8],
    stderr: &[u8],
) -> Result<(u64, u64, f64, Option<u64>, String), String> {
    let stdout = String::from_utf8_lossy(stdout);
    let stderr = String::from_utf8_lossy(stderr);
    let output = format!("{stdout}\n{stderr}");
    let version = output
        .lines()
        .find(|line| line.starts_with("TLC2 Version"))
        .map(str::trim)
        .ok_or_else(|| "TLC did not report its version".to_owned())?
        .to_owned();
    let count_word = output
        .lines()
        .rev()
        .find(|line| line.contains(" distinct state") && line.contains(" found"))
        .and_then(|line| {
            let words: Vec<&str> = line.split_whitespace().collect();
            words
                .iter()
                .position(|word| word.starts_with("distinct"))
                .and_then(|index| index.checked_sub(1))
                .and_then(|index| words.get(index))
                .copied()
        })
        .ok_or_else(|| "TLC did not report distinct states".to_owned())?;
    let generated_word = output
        .lines()
        .rev()
        .find(|line| line.contains(" states generated"))
        .and_then(|line| {
            line.strip_prefix("Progress(")
                .and_then(|line| line.split_once(')'))
                .map(|(generated, _)| generated)
                .or_else(|| line.split_whitespace().next())
        })
        .ok_or_else(|| "TLC did not report generated states".to_owned())?;
    let words: Vec<&str> = output.split_whitespace().collect();
    let states = count_word
        .replace(',', "")
        .parse::<u64>()
        .map_err(|error| format!("invalid TLC distinct states: {error}"))?;
    let generated = generated_word
        .replace(',', "")
        .parse::<u64>()
        .map_err(|error| {
            format!("invalid TLC generated states token {generated_word:?}: {error}")
        })?;
    let successors = generated
        .checked_sub(1)
        .ok_or_else(|| "TLC generated-state count omitted its initial state".to_owned())?;
    let peak_rss_kib = words
        .iter()
        .find_map(|word| word.strip_prefix("peak_rss_kib="))
        .map(|value| {
            value
                .parse::<u64>()
                .map_err(|error| format!("invalid TLC peak RSS: {error}"))
        })
        .transpose()?;
    let elapsed_secs = words
        .iter()
        .find_map(|word| word.strip_prefix("elapsed_s="))
        .ok_or_else(|| "GNU time did not report TLC elapsed seconds".to_owned())?
        .parse::<f64>()
        .map_err(|error| format!("invalid TLC elapsed seconds: {error}"))?;
    Ok((states, successors, elapsed_secs, peak_rss_kib, version))
}

fn parse_u64(value: Option<&str>, label: &str) -> Result<u64, String> {
    value
        .ok_or_else(|| format!("missing {label}"))?
        .parse()
        .map_err(|error| format!("invalid {label}: {error}"))
}

fn parse_usize(value: Option<&str>, label: &str) -> Result<usize, String> {
    value
        .ok_or_else(|| format!("missing {label}"))?
        .parse()
        .map_err(|error| format!("invalid {label}: {error}"))
}

fn parse_f64(value: Option<&str>, label: &str) -> Result<f64, String> {
    value
        .ok_or_else(|| format!("missing {label}"))?
        .parse()
        .map_err(|error| format!("invalid {label}: {error}"))
}

fn parse_optional_u64(value: Option<&str>, label: &str) -> Result<Option<u64>, String> {
    match value {
        Some("unavailable") => Ok(None),
        Some(value) => value
            .parse()
            .map(Some)
            .map_err(|error| format!("invalid {label}: {error}")),
        None => Err(format!("missing {label}")),
    }
}
