// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare the QSL and TLC reachable-state graphs for the QSL-1907 models.
//!
//! `fsl-bench-tlc-compare matrix` runs the paired cases (two-phase commit
//! and mutex) and prints CSV rows. TLC runs in an official
//! Eclipse Temurin JRE container. The official jar is downloaded to a Rust-
//! owned temporary directory, verified by SHA256, and removed at exit.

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

#[derive(Debug)]
struct Measurement {
    states: u64,
    edges: u64,
    no_op_edges: u64,
    elapsed_secs: f64,
    peak_rss_kib: Option<u64>,
    workers: usize,
    version: Option<String>,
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
         safety: fsl-bench-tlc-compare safety two-phase-commit <12|14>"
    );
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1);
    match arguments.next().as_deref() {
        Some("--qsl-child") => run_qsl_child(&mut arguments),
        Some("matrix") => run_matrix(&mut arguments),
        Some("case") => run_case(&mut arguments),
        Some("safety") => run_safety_case(&mut arguments),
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
    println!("family,n,qsl_states,qsl_retained_edges,qsl_action_edges,qsl_noop_edges,qsl_wall_s,qsl_end_to_end_states_s,qsl_peak_rss_kib,qsl_workers,tlc_states,tlc_successors,tlc_wall_s,tlc_java_process_states_s,tlc_peak_rss_kib,tlc_workers,tlc_version,expected_states,counts_match,action_edges_match");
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

fn run_safety_pair(size: usize, jar: &Path) -> Result<(), String> {
    let qsl = check_safety(Family::TwoPhaseCommit, size)?;
    let tlc = run_tlc(Family::TwoPhaseCommit, size, jar)?;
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
    let tlc = run_tlc(family, size, jar)?;
    let expected = family.expected_states(size);
    let qsl_action_edges = qsl
        .edges
        .checked_sub(qsl.no_op_edges)
        .ok_or_else(|| "QSL no-op edge count exceeds retained edges".to_owned())?;
    let matches = qsl.states == tlc.states && qsl.states == expected;
    let action_edges_match = qsl_action_edges == tlc.edges;
    println!(
        "{},{size},{},{},{qsl_action_edges},{},{:.3},{:.3},{},{},{},{},{:.3},{:.3},{},{},{},{expected},{matches},{action_edges_match}",
        family.label(),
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
    if matches && action_edges_match {
        Ok(())
    } else {
        Err(format!(
            "{}({size}) mismatch: QSL states {}, TLC states {}, expected {expected}; QSL action edges {qsl_action_edges}, TLC successors {}",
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
                "{} {} {} {} {} {:.9} {} {}",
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
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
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
    Ok(Measurement {
        states,
        edges,
        no_op_edges,
        elapsed_secs,
        peak_rss_kib,
        workers,
        version: None,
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
    Ok(Measurement {
        states: run.graph.stats.nodes,
        edges: run.graph.stats.edges,
        no_op_edges,
        elapsed_secs,
        peak_rss_kib: peak_rss_kib(),
        workers: 1,
        version: None,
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
        "invariant TypeSafety using v over (system: M::System) {{ {type_checks} }}"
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

fn run_tlc(family: Family, size: usize, jar: &Path) -> Result<Measurement, String> {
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
    let output = Command::new("docker")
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
            OsStr::new("-f"),
            OsStr::new("peak_rss_kib=%M elapsed_s=%e"),
            OsStr::new("java"),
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
        .find(|line| line.contains(" states generated"))
        .and_then(|line| line.split_whitespace().next())
        .ok_or_else(|| "TLC did not report generated states".to_owned())?;
    let words: Vec<&str> = output.split_whitespace().collect();
    let states = count_word
        .replace(',', "")
        .parse::<u64>()
        .map_err(|error| format!("invalid TLC distinct states: {error}"))?;
    let generated = generated_word
        .replace(',', "")
        .parse::<u64>()
        .map_err(|error| format!("invalid TLC generated states: {error}"))?;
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
