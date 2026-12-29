// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare the QSL and TLC reachable-state graphs for the QSL-1907 models.
//!
//! `fsl-bench-tlc-compare matrix` runs the paired cases (two-phase commit
//! and mutex) and prints CSV rows. TLC runs as a bounded user-space Java
//! process. The official jar is verified by SHA256 before use.

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::path::Path;
use std::process::{Command, ExitCode};
use std::time::Instant;

use fsl_analyze::model_check::{check_state_graph, StateGraphItem, StateGraphRequest};
use fsl_bench::rss::peak_rss_kib;
use fsl_bench::world::{Model, Operation, World};
use fsl_cst::ParserContext;
use fsl_replay::{ModelCheckLimits, RunEnd};
use stateright::{Checker, Model as StaterightModel, Property};

#[path = "fsl-bench-tlc-compare/tlc_runtime.rs"]
mod tlc_runtime;

use tlc_runtime::{download_tlc_jar, run_tlc_config, tlc_jvm_version, tlc_options};
const SIZES: [usize; 3] = [3, 5, 7];

#[path = "fsl-bench-tlc-compare/large_commit.rs"]
mod large_commit;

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
    variant: Variant,
    family: Family,
    size: usize,
) -> Result<(String, String, u64), String> {
    let mut levels = BTreeMap::<u64, u64>::new();
    for node in &run.graph.nodes {
        *levels.entry(node.depth).or_default() += 1;
    }
    let mut projected = BTreeMap::<(u64, usize, u64), u64>::new();
    let mut no_op_sources = vec![false; run.graph.nodes.len()];
    let no_op_label = match variant {
        Variant::Split => action_count(family, size),
        Variant::FullFrame => 1,
        Variant::NoOp => 0,
    };
    let no_op_name = format!("step{no_op_label}");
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
        let label = if variant == Variant::FullFrame && operation_name == "step" {
            0
        } else {
            operation_name
                .strip_prefix("step")
                .and_then(|suffix| suffix.parse::<usize>().ok())
                .ok_or_else(|| format!("unexpected QSL operation name {operation_name:?}"))?
        };
        if operation_name == no_op_name {
            let seen = &mut no_op_sources[edge.source.index()];
            if edge.source != edge.target || *seen {
                return Err("QSL no-op is not one self-loop per source".to_owned());
            }
            *seen = true;
        } else if label >= no_op_label
            || (variant == Variant::FullFrame && operation_name != "step")
        {
            return Err(format!("unexpected QSL operation label {operation_name:?}"));
        }
        *projected
            .entry((source_depth, label, target_depth))
            .or_default() += 1;
    }
    if no_op_sources.contains(&false) {
        return Err("QSL graph is missing a labeled no-op self-loop".to_owned());
    }
    Ok((
        level_profile(&levels),
        projection_profile(&projected),
        run.graph.stats.nodes,
    ))
}

#[derive(Debug)]
struct Measurement {
    states: u64,
    edges: u64,
    no_op_edges: u64,
    depth: Option<u64>,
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
         large graph: fsl-bench-tlc-compare large-commit <11|13>\n\
         small safety controls: fsl-bench-tlc-compare safety-controls\n\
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
        Some("large-commit") => large_commit::run(&mut arguments),
        Some("safety-controls") => run_safety_controls(&mut arguments),
        Some("safety") => run_safety_case(&mut arguments),
        Some("safety-qsl") => run_safety_qsl_case(&mut arguments),
        Some("--qsl-safety-child") => safety::qsl_child_entry(&mut arguments),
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
    println!("family,n,qsl_states,qsl_retained_edges,qsl_action_edges,qsl_noop_edges,qsl_wall_s,qsl_states_s,qsl_peak_rss_kib,qsl_workers,oracle_states,oracle_edges,oracle_action_edges,oracle_wall_s,oracle_states_s,oracle_peak_rss_kib,oracle_depth,oracle_level_buckets,oracle_projected_multigraph_rows,stateright_states,stateright_generated_including_initial,stateright_depth,stateright_wall_s,stateright_states_s,stateright_peak_rss_kib,tlc_ordinary_states,tlc_ordinary_successors,tlc_ordinary_wall_s,tlc_ordinary_states_s,tlc_ordinary_peak_rss_kib,tlc_ordinary_workers,tlc_c1_states,tlc_c1_successors,tlc_c1_wall_s,tlc_c1_states_s,tlc_c1_peak_rss_kib,tlc_c1_workers,tlc_version,tlc_jvm_version,tlc_ordinary_options,tlc_c1_options,expected_states,counts_match,action_edges_match,oracle_level_match,oracle_multigraph_match,stateright_match,tlc_tiers_match,qsl_parent_wall_s,oracle_parent_wall_s,stateright_parent_wall_s,tlc_ordinary_parent_wall_s,tlc_c1_parent_wall_s");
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
        return match run_qsl_graph_child(family, size, variant) {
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

#[path = "fsl-bench-tlc-compare/safety.rs"]
mod safety;

fn run_safety_case(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    safety::paired(arguments)
}

fn run_safety_qsl_case(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    safety::qsl_only(arguments)
}

fn run_tlc_safety_case(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    safety::tlc_only(arguments)
}

fn run_safety_controls(arguments: &mut impl Iterator<Item = String>) -> ExitCode {
    safety::controls(arguments)
}

fn run_pair(family: Family, size: usize, jar: &Path) -> Result<(), String> {
    let qsl_started = Instant::now();
    let qsl = run_qsl_graph_child(family, size, Variant::Split)?;
    let qsl_parent_wall = qsl_started.elapsed().as_secs_f64();
    let oracle_started = Instant::now();
    let oracle = run_oracle_child_process(family, size)?;
    let oracle_parent_wall = oracle_started.elapsed().as_secs_f64();
    let stateright_started = Instant::now();
    let stateright = run_stateright_child_process(family, size)?;
    let stateright_parent_wall = stateright_started.elapsed().as_secs_f64();
    let tlc_started = Instant::now();
    let tlc = run_tlc(family, size, jar, TlcTier::Ordinary)?;
    let tlc_parent_wall = tlc_started.elapsed().as_secs_f64();
    let c1_started = Instant::now();
    let tlc_c1 = run_tlc(family, size, jar, TlcTier::C1)?;
    let c1_parent_wall = c1_started.elapsed().as_secs_f64();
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
        tlc_jvm_version()?.to_owned(),
        tlc_options(TlcTier::Ordinary),
        tlc_options(TlcTier::C1),
        expected.to_string(),
        matches.to_string(),
        action_edges_match.to_string(),
        level_match.to_string(),
        projection_match.to_string(),
        stateright_match.to_string(),
        tlc_tiers_match.to_string(),
        format!("{qsl_parent_wall:.6}"),
        format!("{oracle_parent_wall:.6}"),
        format!("{stateright_parent_wall:.6}"),
        format!("{tlc_parent_wall:.6}"),
        format!("{c1_parent_wall:.6}"),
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

fn graph_size_allowed(family: Family, size: usize) -> bool {
    SIZES.contains(&size) || (family == Family::TwoPhaseCommit && matches!(size, 11 | 13))
}

const GRAPH_WALL_LIMIT_SECS: u64 = 600;

fn graph_child_output(
    child: &str,
    family: Family,
    size: usize,
    variant: Option<Variant>,
) -> Result<Vec<u8>, String> {
    let executable =
        std::env::current_exe().map_err(|error| format!("current executable: {error}"))?;
    let mut command = Command::new("/usr/bin/timeout");
    command
        .arg("--kill-after=5s")
        .arg(format!("{GRAPH_WALL_LIMIT_SECS}s"))
        .arg(executable)
        .arg(child)
        .arg(family.label())
        .arg(size.to_string());
    if let Some(variant) = variant {
        command.arg(variant.label());
    }
    let output = command
        .output()
        .map_err(|error| format!("start {child} for {}({size}): {error}", family.label()))?;
    if output.status.code() == Some(124) {
        return Err(format!(
            "wall-time stop: {child} {}({size}); wall_seconds={GRAPH_WALL_LIMIT_SECS}; exit=124; stdout={:?}; stderr={:?}",
            family.label(),
            String::from_utf8_lossy(&output.stdout).trim(),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let category = if child == "--qsl-child"
            && output.status.code() == Some(1)
            && stderr.starts_with("graph resource stop:")
        {
            "typed QSL resource stop"
        } else {
            "process failure with unproven termination cause"
        };
        return Err(format!(
            "{category}: {child} {}({size}); wall_seconds={GRAPH_WALL_LIMIT_SECS}; status={}; stdout={:?}; stderr={:?}",
            family.label(),
            output.status,
            String::from_utf8_lossy(&output.stdout).trim(),
            stderr.trim(),
        ));
    }
    Ok(output.stdout)
}

fn run_qsl_graph_child(
    family: Family,
    size: usize,
    variant: Variant,
) -> Result<Measurement, String> {
    let output = graph_child_output("--qsl-child", family, size, Some(variant))?;
    parse_qsl_measurement(&output)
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
    if arguments.next().is_some() || !graph_size_allowed(family, size) {
        return usage();
    }
    match check_qsl(family, size, variant) {
        Ok(measurement) => {
            println!(
                "{} {} {} {} {} {:.9} {} {} {} {} {}",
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
                measurement.depth.unwrap_or_default(),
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
    if arguments.next().is_some() || !graph_size_allowed(family, size) {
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
    let output = String::from_utf8(graph_child_output("--oracle-child", family, size, None)?)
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
    if arguments.next().is_some() || !graph_size_allowed(family, size) {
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
    let output = String::from_utf8(graph_child_output(
        "--stateright-child",
        family,
        size,
        None,
    )?)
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
        depth: Some(parse_u64(fields.next(), "QSL graph depth")?),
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
    if !matches!(&run.graph.end, RunEnd::Completed) || !run.graph.open.is_empty() {
        let category = match &run.graph.end {
            RunEnd::Stopped(_) | RunEnd::StoppedShared { .. } => "graph resource stop",
            _ => "QSL graph incomplete",
        };
        let cause = run.graph.open.values().next();
        return Err(format!(
            "{category}: end={:?}; first_open={cause:?}; explored_states={}; retained_edges={}; max_states={}; max_transitions={};",
            run.graph.end, run.graph.stats.nodes, run.graph.stats.edges,
            limits.limits.max_states, limits.limits.max_transitions
        ));
    }
    let (levels, projection, no_op_edges) = graph_profiles(&run, variant, family, size)?;
    Ok(Measurement {
        states: run.graph.stats.nodes,
        edges: run.graph.stats.edges,
        no_op_edges,
        elapsed_secs,
        peak_rss_kib: peak_rss_kib(),
        workers: 1,
        version: None,
        depth: Some(run.graph.stats.depth),
        levels,
        projection,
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
    let config = format!("INIT Init\nNEXT Next\nCONSTANT N = {size}\n");
    measure_tlc_output(run_tlc_config(
        family.module_name(),
        family.module_source(),
        &config,
        jar,
        tier,
    )?)
}

fn measure_tlc_output(output: std::process::Output) -> Result<Measurement, String> {
    if !output.status.success() {
        let reason = if output.status.code() == Some(124) {
            format!("TLC reached its {} wall limit", tlc_runtime::CASE_TIMEOUT)
        } else {
            format!("TLC failed with {}", output.status)
        };
        return Err(format!(
            "{reason}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    parse_tlc_measurement(&output.stdout, &output.stderr)
}

fn parse_tlc_measurement(stdout: &[u8], stderr: &[u8]) -> Result<Measurement, String> {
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
    let depth = stdout
        .lines()
        .find_map(|line| line.strip_prefix("The depth of the complete state graph search is "))
        .map(|value| value.trim_end_matches('.').parse::<u64>())
        .transpose()
        .map_err(|error| format!("invalid TLC search depth: {error}"))?;
    Ok(Measurement {
        states,
        edges: successors,
        no_op_edges: 0,
        depth,
        elapsed_secs,
        peak_rss_kib,
        workers: 1,
        version: Some(version),
        levels: String::new(),
        projection: String::new(),
    })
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
