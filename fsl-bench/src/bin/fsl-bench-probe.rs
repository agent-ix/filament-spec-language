// SPDX-License-Identifier: AGPL-3.0-or-later
//! Probe: the counts, outcomes and one-shot measurements the
//! criterion benchmarks do not produce -- which inputs a layer admits or
//! refuses, input sizes in the unit each layer counts, CST identity bytes
//! hashed, and wall time plus peak RSS for inputs too slow to sample
//! repeatedly.
//!
//! ```text
//! fsl-bench-probe parse                     # nesting 0..=64, volume sizes
//! fsl-bench-probe parse-volume <N>          # one parse of N functions, limits raised
//! fsl-bench-probe cst                       # hashed bytes per source byte
//! fsl-bench-probe check <chain|independent|self-recursive|text-cluster|deep-wide|deep-wide-chain> <N>   # one check, one process
//! fsl-bench-probe eval <N>                  # one f0 call on an N-chain
//! fsl-bench-probe model <types> <depth> <members> # record counts, outcomes
//! fsl-bench-probe model-widening <normalize|assemble> <types> # one-shot scaling sample
//! fsl-bench-probe mc <axis> <sizes...>      # one model-check, reach, key or sample run
//! fsl-bench-probe mc-engine-probe <safety|liveness> <objects> <values> # two atoms, engine counters
//! fsl-bench-probe mc-named-probe <safety|liveness> <objects> <values> # exact named axis plus engine counters
//! fsl-bench-probe mc-named-probe-suite # five QSL-5067 named ring measurements
//! fsl-bench-probe mc-marginal <axis> <small...> -- <large...>  # marginal bytes per state
//! fsl-bench-probe package <emit|read|replay/request> <timed-model-count> # isolated package probe
//! fsl-bench-probe census <initial-prepared-probe|source-and-controls> # inventory only
//! fsl-bench-probe census published-examples <examples-root> <full-examples-revision>
//! fsl-bench-probe timed-idle-tail <pieces> # one invariant flat-tail sample run
//! fsl-bench-probe peak-rss prove
//! fsl-bench-probe peak-rss <system> <case> <examples-root>
//! fsl-bench-probe example-observation <system> <case> <examples-root>
//! fsl-bench-probe example-campaign <examples-root> --expected-examples-revision <full-sha> [--pairs <N>] [--case <system>/<case>]... [--refusal-root <root>]
//! fsl-bench-probe example-phases <system> <case> <examples-root>
//! fsl-bench-probe example-edit-replay <examples-root> <full-examples-revision>
//! fsl-bench-probe mc-identity-probe <axis> <objects> <values> [--json]
//! fsl-bench-probe case-heap <system> <case> <examples-root> # request-thread net heap growth
//! ```
//!
//! `check` measures one input per process because peak RSS is process-wide
//! and monotone (`fsl_bench::rss`); run it once per size.

use std::io::Write;
use std::num::NonZeroUsize;
use std::process::{Command, ExitCode};
use std::time::Instant;

use fsl_bench::check::{self, call_head, completed_with_five, linked_chain};
use fsl_bench::mc::{self, AxisError, Work};
use fsl_bench::model::{self, ModelShape};
use fsl_bench::package;
use fsl_bench::parse::{self, ParseOutcome, ParseSession};
use fsl_bench::rss::peak_rss_kib;
use fsl_bench::run_record::corpus::source_and_controls_census;
use fsl_bench::run_record::initial_prepared_probe_census;
use fsl_bench::timed_idle;
use fsl_cst::ParserContext;
use fsl_eval::simulation::model::ModelSystem;
use fsl_semantics::model::domain_package::DomainPackageRecord;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics_model::model::population::BoundedAdmissionOutcome;
use ix_trace_rs::{implements, string_edge};

/// The parser volume sizes the probe reports (functions per source).
const VOLUME_SIZES: [usize; 6] = [100, 500, 1_000, 2_000, 3_000, 4_000];

fn usage() -> ExitCode {
    eprintln!(
        "usage: fsl-bench-probe parse | cst | check <chain|independent|self-recursive|text-cluster|deep-wide|deep-wide-chain> <N> | eval <N> | timed-idle-tail <pieces> | peak-rss prove | peak-rss <system> <case> <examples-root> | example-observation <system> <case> <examples-root> | example-campaign <examples-root> --expected-examples-revision <full-sha> [--pairs <N>] [--case <system>/<case>]... [--refusal-root <root>] | example-phases <system> <case> <examples-root> | case-heap <system> <case> <examples-root> | model <types> <depth> <members> | model-widening <normalize|assemble> <types> | mc <axis> <sizes...> | mc-engine-probe <safety|liveness> <objects> <values> | mc-named-probe <safety|liveness> <objects> <values> | mc-named-probe-suite | mc-marginal <axis> <sizes...> -- <sizes...> | package <emit|read|replay/request> <timed-model-count> | package overlap <emit|read|replay> <models> <sum-additions> <let-bindings> | census <initial-prepared-probe|source-and-controls>"
    );
    eprintln!(
        "       fsl-bench-probe census published-examples <examples-root> <full-examples-revision>"
    );
    eprintln!(
        "       fsl-bench-probe example-edit-replay <examples-root> <full-examples-revision>"
    );
    ExitCode::from(2)
}

fn size(argument: Option<&String>) -> Option<usize> {
    argument?.replace('_', "").parse().ok()
}

fn rss() -> String {
    peak_rss_kib().map_or_else(|| "unavailable".to_owned(), |kib| kib.to_string())
}

fn describe(outcome: &ParseOutcome) -> String {
    match outcome {
        ParseOutcome::Admitted { tokens, nodes } => {
            format!("admitted tokens={tokens} nodes={nodes}")
        }
        ParseOutcome::Recovered { first_code } => {
            format!("recovered first_code={}", first_code.unwrap_or("none"))
        }
        ParseOutcome::Refused {
            code,
            cause,
            message,
        } => format!("refused code={code} cause={cause} message={message:?}"),
    }
}

fn probe_parse(session: &ParseSession) {
    let mut max_admitted = None;
    for depth in 0..=64 {
        let text = parse::nested_source(depth);
        let outcome = ParseOutcome::of(&parse::parse(session, &text));
        println!(
            "parse.depth depth={depth} bytes={} {}",
            text.len(),
            describe(&outcome)
        );
        if outcome.is_admitted() {
            max_admitted = Some(depth);
        }
    }
    println!(
        "parse.depth.max_admitted {}",
        max_admitted.map_or_else(|| "none".to_owned(), |depth| depth.to_string())
    );
    for functions in VOLUME_SIZES {
        let text = parse::volume_source(functions);
        let outcome = ParseOutcome::of(&parse::parse(session, &text));
        println!(
            "parse.volume functions={functions} bytes={} {}",
            text.len(),
            describe(&outcome)
        );
    }
}

fn probe_cst(session: &ParseSession) {
    let mut inputs: Vec<(String, String)> = VOLUME_SIZES
        .iter()
        .map(|&functions| {
            (
                format!("volume functions={functions}"),
                parse::volume_source(functions),
            )
        })
        .collect();
    inputs.extend(
        (0..=4).map(|depth| (format!("nested depth={depth}"), parse::nested_source(depth))),
    );
    for (label, text) in inputs {
        match parse::parse(session, &text) {
            Ok(parsed) if parsed.is_admissible() => {
                println!(
                    "cst.nodes {label} source_bytes={} nodes={}",
                    text.len(),
                    parsed.cst().nodes().len(),
                );
            }
            other => println!("cst.nodes {label} {}", describe(&ParseOutcome::of(&other))),
        }
    }
}

/// `#[string_edge]`: `shape` is a command-line word, matched here to pick
/// the generator; it selects no family semantics.
#[string_edge]
fn probe_check(shape: &str, functions: usize) -> ExitCode {
    let declarations = match shape {
        "chain" => check::call_chain(functions),
        "independent" => check::independent(functions),
        "self-recursive" => fsl_bench::recursion::self_recursive(functions),
        "text-cluster" => fsl_bench::text_cluster::text_cluster(functions),
        // `functions` is the field-name length here.
        "deep-wide" => fsl_bench::text_cluster::deep_wide(
            fsl_bench::text_cluster::DEEP_WIDE_CHAIN,
            fsl_bench::text_cluster::DEEP_WIDE_LEVELS,
            functions,
        ),
        // `functions` is the chain length here, with one-byte names.
        "deep-wide-chain" => fsl_bench::text_cluster::deep_wide(
            functions,
            fsl_bench::text_cluster::DEEP_WIDE_LEVELS,
            1,
        ),
        _ => return usage(),
    };
    let start = Instant::now();
    let result = check::check(declarations);
    let elapsed = start.elapsed();
    let verdict = match &result {
        Ok(_) => "checked".to_owned(),
        Err(refusals) => format!(
            "refused refusals={} first={:?}",
            refusals.len(),
            refusals.first().map(|refusal| &refusal.cause)
        ),
    };
    println!(
        "check shape={shape} functions={functions} wall_ms={:.1} peak_rss_kib={} {verdict}",
        elapsed.as_secs_f64() * 1e3,
        rss()
    );
    ExitCode::SUCCESS
}

fn probe_eval(functions: usize) -> ExitCode {
    let package = linked_chain(functions);
    let objects = ObjectEnvironment::default();
    let start = Instant::now();
    let evaluation = call_head(&package, &objects);
    let elapsed = start.elapsed();
    let valid = completed_with_five(&evaluation);
    println!(
        "eval frames={functions} wall_us={:.1} completed_with_five={} peak_rss_kib={}",
        elapsed.as_secs_f64() * 1e6,
        valid,
        rss()
    );
    if valid {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn probe_timed_idle_tail(pieces: usize, parser: &fsl_cst::ParserContext) -> ExitCode {
    let Some(formula) = timed_idle::invariant_flat_formula(pieces) else {
        eprintln!("pieces must be even and at least 4");
        return ExitCode::from(2);
    };
    let world = match timed_idle::flat_dense_tail_world(&formula, parser) {
        Ok(world) => world,
        Err(error) => {
            eprintln!("timed idle-tail model refused: {error}");
            return ExitCode::FAILURE;
        }
    };
    let start = Instant::now();
    let outcome = timed_idle::run_flat_dense_tail(&world);
    let elapsed = start.elapsed();
    match outcome {
        Ok(fsl_replay::statistical::StatisticalOutcome::Completed(verdict)) => println!(
            "timed_idle_tail pieces={pieces} samples={} decision={:?} wall_us={:.1} peak_rss_kib={}",
            verdict.basis.samples,
            verdict.decision,
            elapsed.as_secs_f64() * 1e6,
            rss()
        ),
        Ok(fsl_replay::statistical::StatisticalOutcome::Stopped { stop, partial, .. }) => println!(
            "timed_idle_tail pieces={pieces} samples={} stopped={stop:?} wall_us={:.1} peak_rss_kib={}",
            partial.samples,
            elapsed.as_secs_f64() * 1e6,
            rss()
        ),
        Ok(fsl_replay::statistical::StatisticalOutcome::Unsupported { cause, .. }) => println!(
            "timed_idle_tail pieces={pieces} unsupported={cause:?} wall_us={:.1} peak_rss_kib={}",
            elapsed.as_secs_f64() * 1e6,
            rss()
        ),
        Err(error) => {
            eprintln!("timed idle-tail request failed: {error}");
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
}

/// One isolated package or replay request, with setup excluded from elapsed
/// time and process peak RSS retained for the size.
#[string_edge]
fn probe_package(axis: &str, count: usize) -> ExitCode {
    match axis {
        "replay/request" => probe_isolated_replay(count),
        "emit" => probe_package_fixture(PackageAxis::Emit, count),
        "read" => probe_package_fixture(PackageAxis::Read, count),
        _ => {
            eprintln!("unknown package axis: {axis}");
            ExitCode::from(2)
        }
    }
}

#[derive(Clone, Copy)]
enum OverlapAxis {
    Emit,
    Read,
    Replay,
}

trait PhaseOutput {}

impl<T> PhaseOutput for T {}

impl std::fmt::Display for OverlapAxis {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            Self::Emit => "emit",
            Self::Read => "read",
            Self::Replay => "replay",
        })
    }
}

/// One fresh-process timed-package operation with the exact overlap source
/// fixture. Fixture preparation ends before the handoff RSS sample; allocator
/// measurements retain the phase output through the allocator snapshot.
fn probe_package_overlap(
    axis: OverlapAxis,
    count: usize,
    sum_additions: usize,
    let_bindings: usize,
) -> ExitCode {
    let prepare = || -> Result<_, String> {
        let (fixture, unit) = if matches!(axis, OverlapAxis::Replay) {
            package::observed_temporal_control_fixture(count, sum_additions, let_bindings)?
        } else {
            (
                package::fixture_with_workload(count, sum_additions, let_bindings)?,
                package::source_with_workload(count, sum_additions, let_bindings),
            )
        };
        let replay_requests = if matches!(axis, OverlapAxis::Replay) {
            (0..2)
                .map(|_| package::observed_temporal_replay_request(&fixture, &unit))
                .collect::<Result<Vec<_>, _>>()?
        } else {
            Vec::new()
        };
        Ok((fixture, unit, replay_requests))
    };
    #[cfg(feature = "heap-probe")]
    let (prepared, setup_profile) = {
        let mut prepared = None;
        let profile = allocation_counter::measure(|| prepared = Some(prepare()));
        (
            prepared.expect("measured fixture preparation stores its result"),
            profile,
        )
    };
    #[cfg(not(feature = "heap-probe"))]
    let (prepared, setup_profile) = (prepare(), None::<()>);
    let (fixture, unit, replay_requests) = match prepared {
        Ok(prepared) => prepared,
        Err(error) => {
            eprintln!("overlap fixture refused: {error}");
            return ExitCode::FAILURE;
        }
    };
    #[cfg(feature = "heap-probe")]
    let setup_live_bytes = setup_profile.bytes_current;
    #[cfg(not(feature = "heap-probe"))]
    let setup_live_bytes = {
        let _ = setup_profile;
        "unavailable".to_owned()
    };
    #[cfg(feature = "heap-probe")]
    let setup_peak_bytes = setup_profile.bytes_max.to_string();
    #[cfg(not(feature = "heap-probe"))]
    let setup_peak_bytes = "unavailable";
    let replay_request_document_bytes = replay_requests
        .iter()
        .map(|(request, _)| request.documents.iter().map(Vec::len).sum::<usize>())
        .sum::<usize>();
    let replay_request_count = replay_requests.len();
    if matches!(axis, OverlapAxis::Replay) {
        let temporal_started = Instant::now();
        #[cfg(feature = "heap-probe")]
        let (temporal_succeeded, temporal_profile) = {
            let mut succeeded = false;
            let profile = allocation_counter::measure(|| {
                succeeded = fsl_bench::temporal_trace::overlap_timestamped_clause_phase()
                    .disposition
                    .exit_code()
                    == 0;
            });
            (succeeded, profile)
        };
        #[cfg(not(feature = "heap-probe"))]
        let temporal_succeeded = fsl_bench::temporal_trace::overlap_timestamped_clause_phase()
            .disposition
            .exit_code()
            == 0;
        let temporal_wall_ms = temporal_started.elapsed().as_secs_f64() * 1e3;
        #[cfg(feature = "heap-probe")]
        let temporal_heap = format!(
            "temporal_phase_allocations={} temporal_phase_live_bytes={} temporal_phase_peak_bytes={}",
            temporal_profile.count_total,
            temporal_profile.bytes_current,
            temporal_profile.bytes_max
        );
        #[cfg(not(feature = "heap-probe"))]
        let temporal_heap = "temporal_phase_allocations=unavailable temporal_phase_live_bytes=unavailable temporal_phase_peak_bytes=unavailable";
        println!(
            "temporal-clause-phase route=ClauseRunRequest::SampledTemporal trace=Timestamped profile=finite-window fixture=temporal_trace/Window wall_ms={temporal_wall_ms:.6} peak_rss_kib={} {temporal_heap} succeeded={temporal_succeeded}",
            rss()
        );
        if !temporal_succeeded {
            return ExitCode::FAILURE;
        }
    }
    let mut replay_requests = replay_requests.into_iter();
    let mut run = || -> (bool, Box<dyn PhaseOutput + '_>) {
        match axis {
            OverlapAxis::Emit => {
                let checked_package = fixture.checked.package();
                let limits = fixture.emission_limits;
                let cancel = filament_exact::Cancel::new();
                let mut owner = fsl_package::UseEmissionBudget::new(limits, &cancel);
                let result = fsl_package::source_emission_operation(checked_package, &mut owner)
                    .and_then(|mut operation| {
                        operation.emit(
                            &fsl_package::EmitRequest::new(limits)
                                .selections(&fixture.temporal_selections)
                                .regions(&|location| {
                                    checked_package.checker_record().region(location)
                                }),
                        )
                    });
                let succeeded = result.as_ref().is_ok_and(|emission| {
                    emission.package().bytes() == fixture.emission.package().bytes()
                });
                (succeeded, Box::new(result))
            }
            OverlapAxis::Read => {
                let identity =
                    fsl_semantics::library::LibraryName::new("package").expect("library identity");
                let result = fsl_package::read_evaluation_emission_under(
                    fixture.checked.package(),
                    &fixture.emission,
                    identity,
                    &fixture.packages,
                    package::read_limits(),
                    fsl_package::EmitLimits::new(1 << 32),
                    fsl_package::SourceWitnessSupplier::new(&fixture.emission),
                    &filament_exact::Cancel::new(),
                );
                let succeeded = result
                    .as_ref()
                    .is_ok_and(|read| read.canonical_bytes() == fixture.emission.package().bytes());
                (succeeded, Box::new(result))
            }
            OverlapAxis::Replay => {
                let limits = fsl_replay::ReplayLimits::default().with_input_bytes(1 << 30);
                let (request, temporal_selections) = replay_requests
                    .next()
                    .expect("one prepared temporal request per probe pass");
                let decoded = fsl_replay::decode_replay_request(request, limits);
                let value_limits = decoded
                    .as_ref()
                    .map(|request| request.value_limits())
                    .unwrap_or(fsl_bench::world::AMPLE);
                let bounds = fsl_bench::route::bounds(value_limits);
                let mut context = fsl_bench::route::root(&bounds);
                let storage = fsl_bench::route::builder();
                let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
                    fsl_foundation::budget::OutputAdmissionLimits {
                        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                    },
                );
                let result = fsl_replay::replay(fsl_replay::ReplayJob {
                    route: fsl_replay::ReplayRoute::Source {
                        temporal_selections: &temporal_selections,
                    },
                    ..fsl_replay::ReplayJob::new(
                        decoded,
                        &fixture.packages,
                        limits,
                        &mut context,
                        &mut output_owner,
                        &storage,
                    )
                });
                let succeeded = result
                    .as_ref()
                    .is_ok_and(package::observed_temporal_replay_completed);
                (succeeded, Box::new(result))
            }
        }
    };
    let handoff_rss_kib = peak_rss_kib();
    let wall_started = Instant::now();
    let (wall_succeeded, wall_output) = run();
    let wall_ms = wall_started.elapsed().as_secs_f64() * 1e3;
    drop(wall_output);
    let started = Instant::now();
    #[cfg(feature = "heap-probe")]
    let ((succeeded, _allocation_output), allocation) = {
        let mut output = None;
        let allocation = allocation_counter::measure(|| output = Some(run()));
        (
            output.expect("measured overlap phase stores its result"),
            allocation,
        )
    };
    #[cfg(not(feature = "heap-probe"))]
    let (succeeded, _allocation_output, allocation) = {
        let (succeeded, output) = run();
        (succeeded, output, None::<()>)
    };
    let _allocation_wall_ms = started.elapsed().as_secs_f64() * 1e3;
    let peak_rss_kib =
        peak_rss_kib().map_or_else(|| "unavailable".to_owned(), |kib| kib.to_string());
    let handoff_rss_kib =
        handoff_rss_kib.map_or_else(|| "unavailable".to_owned(), |kib| kib.to_string());
    let emission_bytes = fixture.emission.package().bytes().len();
    let document_bytes = fixture.documents.iter().map(Vec::len).sum::<usize>();
    let use_limits = fixture.emission_limits;
    #[cfg(feature = "heap-probe")]
    let allocation_fields = format!(
        "phase_allocations={} phase_live_bytes={} phase_peak_bytes={}",
        allocation.count_total, allocation.bytes_current, allocation.bytes_max
    );
    #[cfg(not(feature = "heap-probe"))]
    let allocation_fields = {
        let _ = allocation;
        "phase_allocations=unavailable phase_live_bytes=unavailable phase_peak_bytes=unavailable"
            .to_owned()
    };
    println!(
        "axis=package/overlap/{axis} M={count} sum_additions={sum_additions} let_bindings={let_bindings} source_token_limit={} source_node_limit={} use_location_steps={} use_location_storage={} fixture={} fixture_handoff=[setup_live_bytes:{setup_live_bytes},setup_peak_bytes:{setup_peak_bytes},source_bytes:{},emission_bytes:{emission_bytes},model_document_bytes:{document_bytes},replay_request_document_bytes:{replay_request_document_bytes},replay_requests:{replay_request_count}] handoff_peak_rss_kib={handoff_rss_kib} wall_ms={wall_ms:.6} peak_rss_kib={peak_rss_kib} {allocation_fields} wall_succeeded={wall_succeeded} succeeded={succeeded}",
        package::source_token_limit(unit.len()),
        package::source_node_limit(unit.len()),
        use_limits.use_location_steps,
        use_limits.use_location_storage,
        if matches!(axis, OverlapAxis::Replay) { "ObservedTemporal-control" } else { "TC-3321" },
        unit.len(),
    );
    if wall_succeeded && succeeded {
        ExitCode::SUCCESS
    } else {
        eprintln!("overlap {axis} failed");
        ExitCode::FAILURE
    }
}

/// Emit a deterministic census denominator without running
/// any workload or claiming measurements.
#[string_edge]
fn probe_census(name: &str) -> ExitCode {
    match name {
        "initial-prepared-probe" => write_census(&initial_prepared_probe_census()),
        "source-and-controls" => write_census(&source_and_controls_census()),
        _ => {
            eprintln!("unknown census: {name}");
            ExitCode::from(2)
        }
    }
}

fn write_census(census: &impl serde::Serialize) -> ExitCode {
    let stdout = std::io::stdout();
    let mut output = stdout.lock();
    match serde_json::to_writer_pretty(&mut output, census) {
        Ok(()) => {
            if writeln!(output).is_ok() {
                ExitCode::SUCCESS
            } else {
                eprintln!("write census newline failed");
                ExitCode::FAILURE
            }
        }
        Err(error) => {
            eprintln!("serialize census: {error}");
            ExitCode::FAILURE
        }
    }
}

/// A package axis the probe measures on a prepared fixture.
#[derive(Clone, Copy, Debug)]
enum PackageAxis {
    Emit,
    Read,
}

impl std::fmt::Display for PackageAxis {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            Self::Emit => "emit",
            Self::Read => "read",
        })
    }
}

#[implements("NFR-141-AC-1", "NFR-141-AC-2")]
fn probe_package_fixture(axis: PackageAxis, count: usize) -> ExitCode {
    let fixture = match package::fixture(count) {
        Ok(fixture) => fixture,
        Err(error) => {
            eprintln!("package fixture refused: {error}");
            return ExitCode::FAILURE;
        }
    };
    if let Some(path) = std::env::var_os("FSL_BENCH_CAPTURE_PACKAGE") {
        let captured = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(path)
            .and_then(|mut file| file.write_all(fixture.emission.package().bytes()));
        return match captured {
            Ok(()) => {
                println!("axis={axis} M={count} captured_fixture_package=true");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("package fixture capture failed: {error}");
                ExitCode::FAILURE
            }
        };
    }
    let read_identity =
        fsl_semantics::library::LibraryName::new("package").expect("benchmark library identity");
    let read_limits = package::read_limits();
    let witness_supplier = fsl_package::SourceWitnessSupplier::new(&fixture.emission);
    let started = Instant::now();
    let parse_calls: Option<u64> = None;
    let checked_package = fixture.checked.package();
    let emit_limits = package::emit_limits(count);
    let succeeded = match axis {
        PackageAxis::Emit => {
            let cancel = filament_exact::Cancel::new();
            let mut owner = fsl_package::UseEmissionBudget::new(emit_limits, &cancel);
            match fsl_package::source_emission_operation(checked_package, &mut owner).and_then(
                |mut operation| {
                    operation.emit(
                        &fsl_package::EmitRequest::new(emit_limits)
                            .selections(&fixture.temporal_selections)
                            .regions(&|location| checked_package.checker_record().region(location)),
                    )
                },
            ) {
                Ok(_) => true,
                Err(error) => {
                    eprintln!("package emit refused: {error:?}");
                    false
                }
            }
        }
        PackageAxis::Read => match fsl_package::read_evaluation_emission_under(
            checked_package,
            &fixture.emission,
            read_identity,
            &fixture.packages,
            read_limits,
            emit_limits,
            witness_supplier,
            &filament_exact::Cancel::new(),
        ) {
            Ok(_) => true,
            Err(error) => {
                eprintln!("package read refused: {error:?}");
                false
            }
        },
    };
    let elapsed_ms = started.elapsed().as_secs_f64() * 1e3;
    let peak_rss = rss();
    let parse_calls =
        parse_calls.map_or_else(|| "unavailable".to_owned(), |calls| calls.to_string());
    println!(
        "axis={axis} M={count} package_bytes={} wall_ms={elapsed_ms:.6} peak_rss_kib={peak_rss} parse_calls_per_source_document={parse_calls} source_documents=1 succeeded={succeeded}", fixture.emission.package().bytes().len()
    );
    if succeeded {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn probe_isolated_replay(count: usize) -> ExitCode {
    let artifact_dir = std::env::temp_dir().join(format!(
        "fsl-bench-replay-probe-{}-{count}",
        std::process::id()
    ));
    if let Err(error) = std::fs::create_dir_all(&artifact_dir) {
        eprintln!("create replay probe artifact directory: {error}");
        return ExitCode::FAILURE;
    }
    let artifact_path = artifact_dir.join("request.json");
    let executable = match std::env::current_exe() {
        Ok(executable) => executable,
        Err(error) => {
            eprintln!("locate replay probe executable: {error}");
            let _ = std::fs::remove_dir_all(&artifact_dir);
            return ExitCode::FAILURE;
        }
    };
    let preparation = Command::new(&executable)
        .arg("package-fixture-worker")
        .arg(count.to_string())
        .arg(&artifact_path)
        .output();
    match preparation {
        Ok(output) if output.status.success() => {
            print!("{}", String::from_utf8_lossy(&output.stdout));
        }
        Ok(output) => {
            eprintln!(
                "replay fixture preparation failed: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            let _ = std::fs::remove_dir_all(&artifact_dir);
            return ExitCode::FAILURE;
        }
        Err(error) => {
            eprintln!("start replay fixture preparation: {error}");
            let _ = std::fs::remove_dir_all(&artifact_dir);
            return ExitCode::FAILURE;
        }
    }
    let replay = Command::new(&executable)
        .arg("package-replay-worker")
        .arg(count.to_string())
        .arg(&artifact_path)
        .output();
    let replay = match replay {
        Ok(output) => output,
        Err(error) => {
            eprintln!("start isolated replay worker: {error}");
            let _ = std::fs::remove_dir_all(&artifact_dir);
            return ExitCode::FAILURE;
        }
    };
    let report = String::from_utf8_lossy(&replay.stdout);
    print!("{report}");
    if !replay.status.success() {
        eprint!("{}", String::from_utf8_lossy(&replay.stderr));
    }
    let write_result = package::ReplayProbeRow::find(&report)
        .map_err(|error| format!("isolated replay worker did not emit a report row: {error}"))
        .and_then(|row| write_replay_probe_report(count, &row.to_string()));
    let _ = std::fs::remove_dir_all(&artifact_dir);
    if let Err(error) = write_result {
        eprintln!("write replay probe report: {error}");
        return ExitCode::FAILURE;
    }
    if replay.status.success() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

#[implements("NFR-160-AC-4")]
fn prepare_replay_probe_artifact(count: usize, path: &std::path::Path) -> ExitCode {
    let fixture = match package::fixture(count) {
        Ok(fixture) => fixture,
        Err(error) => {
            eprintln!("package fixture refused: {error}");
            return ExitCode::FAILURE;
        }
    };
    let unit = package::source(count);
    let invocation = package::invocation_reference();
    let request = match package::timed_replay_request(&fixture, &unit, &invocation) {
        Ok(request) => request,
        Err(error) => {
            eprintln!("replay request refused: {error}");
            return ExitCode::FAILURE;
        }
    };
    let started = Instant::now();
    match package::write_replay_probe_artifact(path, &request) {
        Ok(()) => {
            report_replay_transport("write", count, path, &request, started.elapsed());
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("prepare replay probe artifact: {error}");
            ExitCode::FAILURE
        }
    }
}

fn report_replay_transport(
    direction: &str,
    count: usize,
    path: &std::path::Path,
    request: &fsl_replay::ReplayRequestWire,
    elapsed: std::time::Duration,
) {
    let transport_bytes = std::fs::metadata(path).map_or_else(
        |_| "unavailable".to_owned(),
        |metadata| metadata.len().to_string(),
    );
    let package_bytes = request.package.bytes().len();
    println!(
        "replay-transport direction={direction} M={count} transport_bytes={transport_bytes} package_bytes={package_bytes} wall_ms={:.6}",
        elapsed.as_secs_f64() * 1e3,
    );
}

#[implements("NFR-160-AC-4")]
fn replay_probe_worker(count: usize, path: &std::path::Path) -> ExitCode {
    let read_started = Instant::now();
    let request = match package::read_replay_probe_artifact(path) {
        Ok(request) => request,
        Err(error) => {
            eprintln!("replay probe request reconstruction failed: {error}");
            return ExitCode::FAILURE;
        }
    };
    report_replay_transport("read", count, path, &request, read_started.elapsed());
    let limits = fsl_replay::ReplayLimits::default().with_input_bytes(1 << 30);
    let packages = match package::packages_for_request(&request) {
        Ok(packages) => packages,
        Err(error) => {
            eprintln!("replay model-package intake failed: {error}");
            return ExitCode::FAILURE;
        }
    };
    let started = Instant::now();
    let decoded = fsl_replay::decode_replay_request(request, limits);
    let decode_ms = started.elapsed().as_secs_f64() * 1e3;
    let replay_started = Instant::now();
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    #[cfg(feature = "counters")]
    let (result, parse_calls, _) = fsl_bench::counters::replay_with_decoded_parse_calls(
        decoded,
        &packages,
        limits,
        &mut output_owner,
    );
    #[cfg(feature = "counters")]
    let parse_calls = Some(parse_calls);
    #[cfg(not(feature = "counters"))]
    let (result, parse_calls) = {
        let value_limits = decoded
            .as_ref()
            .map(|request| request.value_limits())
            .unwrap_or(fsl_bench::world::AMPLE);
        let bounds = fsl_bench::route::bounds(value_limits);
        let mut context = fsl_bench::route::root(&bounds);
        let storage = fsl_bench::route::builder();
        (
            fsl_replay::replay(fsl_replay::ReplayJob::new(
                decoded,
                &packages,
                limits,
                &mut context,
                &mut output_owner,
                &storage,
            )),
            None,
        )
    };
    let row = package::ReplayProbeRow {
        count,
        wall_ms: started.elapsed().as_secs_f64() * 1e3,
        peak_rss_kib: peak_rss_kib(),
        parse_calls_per_source_document: parse_calls,
        source_documents: 1,
        succeeded: result.as_ref().is_ok_and(package::replay_completed),
    };
    println!(
        "replay-stages M={count} request_decode_ms={decode_ms:.6} execution_ms={:.6}",
        replay_started.elapsed().as_secs_f64() * 1e3
    );
    println!("{row}");
    if row.peak_rss_kib.is_none() {
        eprintln!("replay/request requires a numeric peak RSS measurement");
        return ExitCode::FAILURE;
    }
    if row.succeeded {
        ExitCode::SUCCESS
    } else {
        eprintln!("replay/request failed: {result:?}");
        ExitCode::FAILURE
    }
}

fn write_replay_probe_report(count: usize, row: &str) -> Result<(), String> {
    let path = if let Some(path) = std::env::var_os("FSL_PACKAGE_PROBE_REPORT") {
        std::path::PathBuf::from(path)
    } else {
        std::env::var_os("CARGO_TARGET_DIR")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|| std::path::PathBuf::from("target"))
            .join("package-probe-report")
            .join(format!("replay-{count}"))
    };
    let parent = path
        .parent()
        .ok_or_else(|| "replay probe report path has no parent directory".to_owned())?;
    std::fs::create_dir_all(parent)
        .map_err(|error| format!("create replay probe report directory: {error}"))?;
    std::fs::write(&path, row.as_bytes())
        .map_err(|error| format!("write {}: {error}", path.display()))
}

fn probe_model(shape: ModelShape, members: usize) -> ExitCode {
    let document = model::document(shape);
    let bytes = document.len();
    let offer = model::offer(document);
    let domain_package = match model::intake(&offer) {
        Ok(domain_package) => std::sync::Arc::new(domain_package),
        Err(failure) => {
            println!("model intake refused: {failure:?}");
            return ExitCode::FAILURE;
        }
    };
    let count = |pick: fn(&DomainPackageRecord) -> bool| {
        domain_package
            .records
            .iter()
            .filter(|record| pick(record))
            .count()
    };
    println!(
        "model.intake types={} depth={} document_bytes={bytes} records={} object_types={} fields={} populations={}",
        shape.types,
        shape.depth,
        domain_package.records.len(),
        count(|record| matches!(record, DomainPackageRecord::ObjectType(_))),
        count(|record| matches!(record, DomainPackageRecord::FieldMember(_))),
        count(|record| matches!(record, DomainPackageRecord::Population(_))),
    );
    let view = model::view(&domain_package);
    println!(
        "model.normalize declarations={} type_identities={}",
        view.declarations().len(),
        view.type_identities().len()
    );
    let universe = view.object_universe_of(&model::key(&model::chain_type(0)));
    println!("model.universe ok={}", universe.is_some());
    let population = model::population_document(shape, members);
    match model::admit_population(&view, &population) {
        Ok(BoundedAdmissionOutcome::Admitted(binding)) => {
            println!("model.admit members={}", binding.members().len());
        }
        Ok(other) => println!("model.admit not admitted: {other:?}"),
        Err(stop) => println!("model.admit stopped: {stop:?}"),
    }
    ExitCode::SUCCESS
}

/// One normalization or assembly sample of the widening-redefinition shape.
/// Fixture construction stays outside the timed region.
/// `#[string_edge]`: `mode` selects which widening operation to measure.
#[string_edge]
#[implements("NFR-141-AC-16")]
fn probe_model_widening(mode: &str, types: usize) -> ExitCode {
    if !model::WIDENING_REDEFINITION_TYPES.contains(&types) {
        eprintln!(
            "widening-redefinition types must be one of {:?}",
            model::WIDENING_REDEFINITION_TYPES
        );
        return ExitCode::from(2);
    }

    match mode {
        "normalize" => {
            let document = model::widening_redefinitions_document(types);
            let domain_package = match model::intake(&model::offer(document)) {
                Ok(package) => std::sync::Arc::new(package),
                Err(failure) => {
                    eprintln!("widening package intake refused: {failure:?}");
                    return ExitCode::FAILURE;
                }
            };
            let started = Instant::now();
            let _view = model::view_for_large_shape(&domain_package);
            println!(
                "model.widening.normalize types={types} records={} elapsed_us={}",
                domain_package.records.len(),
                started.elapsed().as_micros()
            );
        }
        "assemble" => {
            let fixture = check::widening_assembly_fixture(types);
            let started = Instant::now();
            let package = match check::assemble_widening_model(fixture) {
                Ok(package) => package,
                Err(refusal) => {
                    eprintln!("widening model assembly refused: {refusal:?}");
                    return ExitCode::FAILURE;
                }
            };
            let elapsed = started.elapsed().as_micros();
            check::assert_widening_assembly_shape(&package, types);
            println!("model.widening.assemble types={types} elapsed_us={elapsed}");
        }
        _ => return usage(),
    }
    ExitCode::SUCCESS
}

/// One parse of `functions` declarations with every S1 limit raised to fit
/// it: wall time and outcome.
fn probe_parse_volume(functions: usize, session: &ParseSession) -> ExitCode {
    let text = parse::volume_source(functions);
    let limits = fsl_cst::SyntaxLimits::default()
        .with_source_bytes(usize::MAX)
        .with_tokens(usize::MAX)
        .with_nodes(usize::MAX);
    let started = Instant::now();
    let parsed = parse::parse_with(session, &text, limits);
    let s1 = started.elapsed().as_millis();
    let outcome = ParseOutcome::of(&parsed);
    let started = Instant::now();
    let built = parsed.is_ok_and(|parsed| fsl_forms::build_unit(&parsed).is_ok());
    println!(
        "functions={functions} bytes={} {} s1_ms={s1} s2_built={built} s2_ms={}",
        text.len(),
        describe(&outcome),
        started.elapsed().as_millis()
    );
    ExitCode::SUCCESS
}

/// Build the world of `axis` at `sizes` and run it once; the run alone is
/// timed. The `Work` and the seconds the run took.
/// `#[string_edge]`: this CLI boundary selects a benchmark axis from its word.
#[string_edge]
#[implements("NFR-141-AC-10")]
fn run_axis(axis: &str, sizes: &[usize], parser: &ParserContext) -> Result<(Work, f64), AxisError> {
    let at = |index: usize| {
        sizes
            .get(index)
            .copied()
            .ok_or_else(|| AxisError(format!("{axis}: missing size {index}")))
    };
    let timed = |run: &mut dyn FnMut() -> Result<Work, AxisError>| {
        let started = Instant::now();
        run().map(|work| (work, started.elapsed().as_secs_f64()))
    };
    let workers = |limit: usize| NonZeroUsize::new(limit).unwrap_or(NonZeroUsize::MIN);
    match axis {
        "state_graph" | "state_graph_symmetric" => {
            let symmetric = axis == "state_graph_symmetric";
            let world = mc::ring_state_graph(at(0)?, at(1)?, symmetric, parser)?;
            timed(&mut || mc::run_state_graph(&world, symmetric))
        }
        "safety" | "safety_spill" | "deadlock" => {
            let world = mc::ring_safety(at(0)?, at(1)?, parser)?;
            timed(&mut || {
                if axis == "safety_spill" {
                    mc::run_safety_spill(&world, false).map(|(work, _)| work)
                } else {
                    mc::run_safety(&world, axis == "deadlock").map(|(work, _)| work)
                }
            })
        }
        "safety_fingerprint64" | "safety_fingerprint64_spill" => {
            let world = mc::ring_safety(at(0)?, at(1)?, parser)?;
            timed(&mut || {
                if axis == "safety_fingerprint64_spill" {
                    mc::run_safety_spill(&world, true).map(|(work, _)| work)
                } else {
                    mc::run_safety_fingerprint64(&world).map(|(work, _)| work)
                }
            })
        }
        "liveness" => {
            let world = mc::ring_liveness(at(0)?, at(1)?, parser)?;
            timed(&mut || mc::run_liveness(&world).map(|(work, _)| work))
        }
        "frame_candidates" => {
            let world = mc::wide(at(0)?, at(1)?, parser)?;
            timed(&mut || mc::run_frame_candidates(&world))
        }
        "observation" => {
            let world = mc::observation(at(0)?, parser)?;
            timed(&mut || mc::run_observation(&world))
        }
        "reach_1" | "reach_2" | "reach_4" | "reach_all" => {
            let world = mc::protocol(at(0)?, parser)?;
            let limit = match axis {
                "reach_1" => workers(1),
                "reach_2" => workers(2),
                "reach_4" => workers(4),
                _ => std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN),
            };
            timed(&mut || mc::run_reach(&world, limit))
        }
        "encode" => {
            let world = mc::keys(at(0)?, at(1)?, parser)?;
            let bounds = fsl_bench::route::bounds(fsl_bench::world::AMPLE);
            let mut context = fsl_bench::route::root(&bounds);
            let system = ModelSystem::new(world.simulation(), &mut context)
                .map_err(|e| AxisError(format!("{e:?}")))?;
            timed(&mut || mc::run_encode(&system, &mut context))
        }
        "sample" => {
            let epsilon = u32::try_from(at(0)?).map_err(|e| AxisError(e.to_string()))?;
            let world = mc::service(epsilon, parser)?;
            let count = sizes.get(1).copied().unwrap_or(1);
            if count == 0 {
                return Err(AxisError("zero workers".to_owned()));
            }
            timed(&mut || mc::run_sample(&world, count))
        }
        other => Err(AxisError(format!("unknown axis {other}"))),
    }
}

/// The sizes after the axis name, up to a `--`, and those after it.
/// `#[string_edge]`: this CLI boundary parses size words and the separator.
#[string_edge]
fn size_lists(arguments: &[String]) -> Result<(Vec<usize>, Vec<usize>), String> {
    let mut halves = arguments.splitn(2, |word| word == "--");
    let parse = |words: &[String]| -> Result<Vec<usize>, String> {
        words
            .iter()
            .map(|word| size(Some(word)).ok_or_else(|| format!("not a size: {word:?}")))
            .collect()
    };
    let first = halves.next().map_or(Ok(Vec::new()), parse)?;
    let second = halves.next().map_or(Ok(Vec::new()), parse)?;
    Ok((first, second))
}

/// `mc <axis> <sizes...>`: one run, one process: states/s, edges/s or
/// samples/s, and peak RSS.
#[implements("NFR-141-AC-10")]
fn probe_axis(axis: &str, sizes: &[usize], parser: &ParserContext) -> ExitCode {
    match run_axis(axis, sizes, parser) {
        Ok((work, seconds)) => {
            println!(
                "axis={axis} sizes={sizes:?} {} secs={seconds:.6} peak_rss_kib={}",
                rates(&work, seconds),
                rss()
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

/// `mc-heap <safety|liveness> <objects> <values>` (requires `heap-probe`):
/// measure only the model-check operation, excluding construction of its
/// world. The allocator peak covers the whole check; it does not isolate a
/// handoff.
#[cfg(feature = "heap-probe")]
#[string_edge]
fn probe_mc_heap(axis: &str, objects: usize, values: usize, parser: &ParserContext) -> ExitCode {
    let world = match axis {
        "safety" => mc::ring_safety(objects, values, parser),
        "liveness" => mc::ring_liveness(objects, values, parser),
        _ => {
            eprintln!("unknown allocation probe axis: {axis}");
            return ExitCode::from(2);
        }
    };
    let world = match world {
        Ok(world) => world,
        Err(error) => {
            eprintln!("allocation probe world refused: {error}");
            return ExitCode::FAILURE;
        }
    };

    let mut result = None;
    // Keep the engine probe unattached here: allocation-counter's nested
    // `measure` aggregation adds child peaks to the outer measurement.
    // Handoff measurements run only on the separate opt-in probe route.
    let allocation = allocation_counter::measure(|| {
        result = Some(match axis {
            "safety" => mc::run_safety(&world, false),
            "liveness" => mc::run_liveness(&world),
            _ => unreachable!("axis was validated before measuring"),
        });
    });
    match result.expect("the measured operation always stores its result") {
        Ok((work, _atoms)) => {
            println!(
                "mc_heap axis={axis} objects={objects} values={values} states={} edges={} whole_check_peak_live_heap_bytes={} whole_check_allocated_bytes_total={}",
                work.states, work.edges, allocation.bytes_max, allocation.bytes_total
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("allocation probe check refused: {error}");
            ExitCode::FAILURE
        }
    }
}

/// `case-heap <system> <case> <examples-root>` (requires `heap-probe`):
/// measure request-thread allocations after resolving the manifest. The
/// counter excludes pre-existing live allocations and allocations on workers.
/// Monitor cases read records inline and discard events, so they exclude the
/// installed CLI's input worker, event rendering, and process-shell overhead.
#[cfg(feature = "heap-probe")]
#[string_edge]
fn probe_case_heap(system: &str, case: &str, examples_root: &std::path::Path) -> ExitCode {
    let resolved = match fsl_bench::external_examples::resolve(examples_root, system, case) {
        Ok(resolved) => resolved,
        Err(error) => {
            eprintln!("case heap probe could not resolve {system}/{case}: {error}");
            return ExitCode::FAILURE;
        }
    };
    let mut result = None;
    let allocation = allocation_counter::measure(|| {
        result = Some(fsl_bench::external_examples::run_resolved(
            &resolved, system, case,
        ));
    });
    match result.expect("the measured case always stores its result") {
        Ok(elapsed) => {
            println!(
                "case_heap system={system} case={case} expected_exit={} wall_ms={:.3} request_thread_peak_net_live_growth_bytes={} request_thread_allocated_bytes_total={}",
                resolved.expected_exit,
                elapsed.as_secs_f64() * 1e3,
                allocation.bytes_max,
                allocation.bytes_total
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("case heap probe failed for {system}/{case}: {error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(feature = "engine-probe")]
#[string_edge]
fn probe_engine_mc(axis: &str, objects: usize, values: usize, parser: &ParserContext) -> ExitCode {
    match mc::run_engine_probe(axis, objects, values, parser) {
        Ok(counts) => {
            let atom_evaluations = match axis {
                "safety"
                | "safety_spill"
                | "safety_fingerprint64"
                | "safety_fingerprint64_spill" => counts.safety_atom_evaluations,
                "liveness" => counts.liveness_atom_evaluations,
                _ => 0,
            };
            let per_product_state = (counts.product_states != 0)
                .then(|| atom_evaluations as f64 / counts.product_states as f64);
            let per_model_key = (axis == "liveness" && counts.distinct_model_keys != 0)
                .then(|| counts.raw_liveness_expansions as f64 / counts.distinct_model_keys as f64);
            println!(
                "mc_engine axis={axis} atoms=2 atom_evaluations={atom_evaluations} atom_evaluations_per_product_state={} safety_atom_evaluations={} liveness_atom_evaluations={} raw_liveness_expansions={} expansions_per_distinct_model_key={} product_states={} distinct_model_keys={} liveness_automaton_key_occurrences={} liveness_distinct_automaton_keys={} liveness_automaton_keys_shared_between_bindings={} liveness_distinct_model_graph_keys={} liveness_model_graph_keys_shared_between_bindings={} liveness_automaton_cache_cumulative_capacity_slots={} liveness_automaton_cache_key_bytes={} liveness_state_id_distinct={} liveness_state_id_reused_occurrences={} liveness_memoized_state_ids={} liveness_product_ref_capacity_slots={} liveness_component_build_peak_net_live_bytes={} liveness_certificate_assembly_peak_net_live_bytes={} liveness_component_handoff_retained_vec_capacity_slots={} safety_certificate_handoff_peak_net_live_bytes={} safety_certificate_handoff_retained_vec_capacity_slots={} refinement_certificate_transfer_peak_net_live_bytes={} refinement_certificate_transfer_node_capacity_slots={} refinement_certificate_transfer_output_vec_capacity_slots={} fingerprint_key_inputs={}",
                per_product_state.map_or_else(|| "n/a".to_owned(), |value| format!("{value:.3}")),
                counts.safety_atom_evaluations,
                counts.liveness_atom_evaluations,
                counts.raw_liveness_expansions,
                per_model_key.map_or_else(|| "n/a".to_owned(), |value| format!("{value:.3}")),
                counts.product_states,
                counts.distinct_model_keys,
                counts.liveness_automaton_key_occurrences,
                counts.liveness_distinct_automaton_keys,
                counts.liveness_automaton_keys_shared_between_bindings,
                counts.liveness_distinct_model_graph_keys,
                counts.liveness_model_graph_keys_shared_between_bindings,
                counts.liveness_automaton_cache_cumulative_capacity_slots,
                counts.liveness_automaton_cache_key_bytes,
                counts.liveness_state_id_distinct,
                counts.liveness_state_id_reused_occurrences,
                counts.liveness_memoized_state_ids,
                counts.liveness_product_ref_capacity_slots,
                counts.liveness_component_build_peak_net_live_bytes,
                counts.liveness_certificate_assembly_peak_net_live_bytes,
                counts.liveness_component_handoff_retained_vec_capacity_slots,
                counts.safety_certificate_handoff_peak_net_live_bytes,
                counts.safety_certificate_handoff_retained_vec_capacity_slots,
                counts.refinement_certificate_transfer_peak_net_live_bytes,
                counts.refinement_certificate_transfer_node_capacity_slots,
                counts.refinement_certificate_transfer_output_vec_capacity_slots,
                counts.fingerprint_key_inputs,
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(feature = "handoff-allocation")]
#[string_edge]
fn probe_named_mc(axis: &str, objects: usize, values: usize, parser: &ParserContext) -> ExitCode {
    match mc::run_named_probe(axis, objects, values, parser) {
        Ok((work, atom_evaluations, snapshot)) => {
            println!(
                "mc_named_probe axis={axis} objects={objects} values={values} work_states={} work_edges={} atom_evaluations={atom_evaluations} snapshot={snapshot:?}",
                work.states, work.edges
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(feature = "handoff-allocation")]
fn probe_named_mc_suite(parser: &ParserContext) -> ExitCode {
    println!(
        "mc_named_probe_suite cases={}",
        mc::QSL_5067_NAMED_PROBE_SUITE.len()
    );
    for case in mc::QSL_5067_NAMED_PROBE_SUITE {
        let result = probe_named_mc(case.axis, case.objects, case.values, parser);
        if result != ExitCode::SUCCESS {
            eprintln!(
                "mc_named_probe_suite failed axis={} objects={} values={}",
                case.axis, case.objects, case.values
            );
            return result;
        }
    }
    ExitCode::SUCCESS
}

/// `mc-marginal <axis> <small sizes...> -- <large sizes...>`: the small run
/// then the large one in one process, so the peak is monotone, and the
/// bytes the large run added per state it added.
#[implements("NFR-141-AC-10")]
fn probe_marginal(axis: &str, arguments: &[String], parser: &ParserContext) -> ExitCode {
    let (small, large) = match size_lists(arguments) {
        Ok(lists) => lists,
        Err(error) => {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
    };
    let (Ok((first, _)), Some(before)) = (run_axis(axis, &small, parser), peak_rss_kib()) else {
        eprintln!("marginal: the small run or its peak RSS is unavailable");
        return ExitCode::FAILURE;
    };
    let (Ok((second, _)), Some(after)) = (run_axis(axis, &large, parser), peak_rss_kib()) else {
        eprintln!("marginal: the large run or its peak RSS is unavailable");
        return ExitCode::FAILURE;
    };
    if second.states <= first.states {
        eprintln!(
            "marginal: the large run reaches {} states, not more than the small run's {}",
            second.states, first.states
        );
        return ExitCode::FAILURE;
    }
    let added = second.states.saturating_sub(first.states);
    let bytes = after.saturating_sub(before).saturating_mul(1024);
    let per_state = bytes
        .checked_div(added)
        .map_or_else(|| "undefined".to_owned(), |per| per.to_string());
    println!("axis={axis} small={small:?} large={large:?} states_added={added} rss_added_bytes={bytes} marginal_bytes_per_state={per_state}");
    ExitCode::SUCCESS
}

fn rates(work: &Work, seconds: f64) -> String {
    let per = |count: u64| {
        if seconds > 0.0 {
            count as f64 / seconds
        } else {
            0.0
        }
    };
    format!(
        "states={} edges={} samples={} key_bytes={} fingerprint_key_inputs={} states_per_s={:.1} edges_per_s={:.1} samples_per_s={:.1}",
        work.states,
        work.edges,
        work.samples,
        work.key_bytes,
        work.fingerprint_key_inputs,
        per(work.states),
        per(work.edges),
        per(work.samples)
    )
}

/// `#[string_edge]`: dispatches the probe's command-line subcommand words.
#[string_edge]
#[implements("NFR-141-AC-10")]
fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let parser = ParseSession::new();
    match arguments.first().map(String::as_str) {
        Some("peak-rss") if arguments.get(1).map(String::as_str) == Some("prove") => {
            let start = Instant::now();
            let result = fsl_bench::prove::Case::new()
                .and_then(|case| case.run().map(|elapsed| (case, elapsed)));
            match result {
                Ok((_case, elapsed)) => {
                    match peak_rss_kib() {
                        Some(kib) => {
                            println!(
                                "case=prove/source/certified wall_ms={:.3} peak_rss_kib={kib}",
                                elapsed.as_secs_f64() * 1e3
                            );
                            ExitCode::SUCCESS
                        }
                        None => {
                            eprintln!("case=prove/source/certified peak RSS is unavailable after {:.3} ms", start.elapsed().as_secs_f64() * 1e3);
                            ExitCode::FAILURE
                        }
                    }
                }
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::FAILURE
                }
            }
        }
        Some("peak-rss") => match (arguments.get(1), arguments.get(2), arguments.get(3)) {
            (Some(system), Some(case), Some(root)) => {
                let start = Instant::now();
                match fsl_bench::external_examples::run(std::path::Path::new(root), system, case) {
                    Ok(elapsed) => match peak_rss_kib() {
                        Some(kib) => {
                            println!(
                                "case={system}/{case} wall_ms={:.3} peak_rss_kib={kib}",
                                elapsed.as_secs_f64() * 1e3
                            );
                            ExitCode::SUCCESS
                        }
                        None => {
                            eprintln!(
                                "case={system}/{case} peak RSS is unavailable after {:.3} ms",
                                start.elapsed().as_secs_f64() * 1e3
                            );
                            ExitCode::FAILURE
                        }
                    },
                    Err(error) => {
                        eprintln!("{error}");
                        ExitCode::FAILURE
                    }
                }
            }
            _ => usage(),
        },
        Some("example-observation") => {
            match (arguments.get(1), arguments.get(2), arguments.get(3)) {
                (Some(system), Some(case), Some(root)) if arguments.len() == 4 => {
                    match fsl_bench::external_examples::observe(
                        std::path::Path::new(root),
                        system,
                        case,
                    ) {
                        Ok(observation) => {
                            let matches_manifest = observation.matches_manifest;
                            let mut output = std::io::stdout().lock();
                            if let Err(error) = serde_json::to_writer(&mut output, &observation) {
                                eprintln!("write example observation: {error}");
                                ExitCode::FAILURE
                            } else if let Err(error) = output.write_all(b"\n") {
                                eprintln!("write example observation newline: {error}");
                                ExitCode::FAILURE
                            } else if matches_manifest {
                                ExitCode::SUCCESS
                            } else {
                                ExitCode::FAILURE
                            }
                        }
                        Err(error) => {
                            eprintln!("{error}");
                            ExitCode::FAILURE
                        }
                    }
                }
                _ => usage(),
            }
        }
        Some("example-campaign") => {
            let Some(root) = arguments.get(1) else {
                return usage();
            };
            let mut expected_examples_revision = None;
            let mut pair_count = 5;
            let mut cases = Vec::new();
            let mut refusal_root = None;
            let mut index = 2;
            while index < arguments.len() {
                match arguments[index].as_str() {
                    "--expected-examples-revision" => {
                        let Some(value) = arguments.get(index + 1) else {
                            return usage();
                        };
                        expected_examples_revision = Some(value.clone());
                        index += 2;
                    }
                    "--pairs" => {
                        let Some(value) = arguments.get(index + 1) else {
                            return usage();
                        };
                        let Ok(value) = value.parse::<usize>() else {
                            return usage();
                        };
                        pair_count = value;
                        index += 2;
                    }
                    "--case" => {
                        let Some(value) = arguments.get(index + 1) else {
                            return usage();
                        };
                        let Some((system, case)) = value.split_once('/') else {
                            return usage();
                        };
                        if system.is_empty() || case.is_empty() || case.contains('/') {
                            return usage();
                        }
                        cases.push((system.to_owned(), case.to_owned()));
                        index += 2;
                    }
                    "--refusal-root" => {
                        let Some(value) = arguments.get(index + 1) else {
                            return usage();
                        };
                        refusal_root = Some(std::path::PathBuf::from(value));
                        index += 2;
                    }
                    _ => return usage(),
                }
            }
            let Some(expected_examples_revision) = expected_examples_revision else {
                return usage();
            };
            match fsl_bench::external_examples::campaign::collect(
                std::path::Path::new(root),
                &expected_examples_revision,
                &cases,
                pair_count,
                refusal_root.as_deref(),
            ) {
                Ok(campaign) => {
                    let mut output = std::io::stdout().lock();
                    if let Err(error) = serde_json::to_writer(&mut output, &campaign) {
                        eprintln!("write example campaign: {error}");
                        ExitCode::FAILURE
                    } else if let Err(error) = output.write_all(b"\n") {
                        eprintln!("write example campaign newline: {error}");
                        ExitCode::FAILURE
                    } else {
                        ExitCode::SUCCESS
                    }
                }
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::FAILURE
                }
            }
        }
        Some("example-edit-replay") if arguments.len() == 3 => {
            let root = std::path::Path::new(&arguments[1]);
            match fsl_bench::example_edit_replay::lock_weak_each_to_strong_each(root, &arguments[2])
            {
                Ok(workflow) => write_census(&workflow),
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::FAILURE
                }
            }
        }
        Some("example-phases") => match (arguments.get(1), arguments.get(2), arguments.get(3)) {
            (Some(system), Some(case), Some(root)) if arguments.len() == 4 => {
                match fsl_bench::example_phases::observe(std::path::Path::new(root), system, case) {
                    Ok(diagnostic) => {
                        let mut output = std::io::stdout().lock();
                        if let Err(error) = serde_json::to_writer(&mut output, &diagnostic) {
                            eprintln!("write example phase diagnostic: {error}");
                            ExitCode::FAILURE
                        } else if let Err(error) = output.write_all(b"\n") {
                            eprintln!("write example phase diagnostic newline: {error}");
                            ExitCode::FAILURE
                        } else {
                            ExitCode::SUCCESS
                        }
                    }
                    Err(error) => {
                        eprintln!("{error}");
                        ExitCode::FAILURE
                    }
                }
            }
            _ => usage(),
        },
        Some("case-heap") => match (arguments.get(1), arguments.get(2), arguments.get(3)) {
            (Some(system), Some(case), Some(root)) => {
                #[cfg(feature = "heap-probe")]
                {
                    probe_case_heap(system, case, std::path::Path::new(root))
                }
                #[cfg(not(feature = "heap-probe"))]
                {
                    let _ = (system, case, root);
                    eprintln!(
                        "enable the `heap-probe` feature for request-thread heap measurements"
                    );
                    ExitCode::from(2)
                }
            }
            _ => usage(),
        },
        Some("parse") => {
            probe_parse(&parser);
            ExitCode::SUCCESS
        }
        Some("parse-volume") => match size(arguments.get(1)) {
            Some(functions) => probe_parse_volume(functions, &parser),
            None => usage(),
        },
        Some("cst") => {
            probe_cst(&parser);
            ExitCode::SUCCESS
        }
        Some("check") => match (arguments.get(1), size(arguments.get(2))) {
            (Some(shape), Some(functions)) => probe_check(shape, functions),
            _ => usage(),
        },
        Some("eval") => match size(arguments.get(1)) {
            Some(functions) => probe_eval(functions),
            None => usage(),
        },
        Some("timed-idle-tail") => match size(arguments.get(1)) {
            Some(pieces) => probe_timed_idle_tail(pieces, parser.context()),
            None => usage(),
        },
        Some("package") => match arguments.get(1).map(String::as_str) {
            Some("emit" | "read") => match size(arguments.get(2)) {
                Some(count) if count > 0 => probe_package(arguments[1].as_str(), count),
                _ => usage(),
            },
            Some("replay/request") => match size(arguments.get(2)) {
                Some(count) if package::EMIT_MODEL_COUNTS.contains(&count) => {
                    probe_package("replay/request", count)
                }
                _ => usage(),
            },
            Some("overlap") if arguments.len() == 6 => {
                let count = size(arguments.get(3));
                let sum_additions = size(arguments.get(4));
                let let_bindings = size(arguments.get(5));
                match (
                    arguments.get(2).map(String::as_str),
                    count,
                    sum_additions,
                    let_bindings,
                ) {
                    (Some("emit"), Some(count), Some(additions), Some(bindings))
                        if package::is_overlap_workload(count, additions, bindings) =>
                    {
                        probe_package_overlap(OverlapAxis::Emit, count, additions, bindings)
                    }
                    (Some("read"), Some(count), Some(additions), Some(bindings))
                        if package::is_overlap_workload(count, additions, bindings) =>
                    {
                        probe_package_overlap(OverlapAxis::Read, count, additions, bindings)
                    }
                    (Some("replay"), Some(count), Some(additions), Some(bindings))
                        if package::is_overlap_workload(count, additions, bindings) =>
                    {
                        probe_package_overlap(OverlapAxis::Replay, count, additions, bindings)
                    }
                    _ => {
                        eprintln!("overlap command requires one exact TC-3321 workload tuple");
                        usage()
                    }
                }
            }
            _ => usage(),
        },
        Some("census") => match arguments.get(1).map(String::as_str) {
            Some("published-examples") if arguments.len() == 4 => {
                let root = std::path::Path::new(&arguments[2]);
                match fsl_bench::example_inventory::collect(root, &arguments[3]) {
                    Ok(inventory) => write_census(&inventory),
                    Err(error) => {
                        eprintln!("{error}");
                        ExitCode::FAILURE
                    }
                }
            }
            Some(name) if arguments.len() == 2 => probe_census(name),
            _ => usage(),
        },
        Some("package-fixture-worker") => match (size(arguments.get(1)), arguments.get(2)) {
            (Some(count), Some(path)) if package::EMIT_MODEL_COUNTS.contains(&count) => {
                prepare_replay_probe_artifact(count, std::path::Path::new(path))
            }
            _ => usage(),
        },
        Some("package-replay-worker") => match (size(arguments.get(1)), arguments.get(2)) {
            (Some(count), Some(path)) if package::EMIT_MODEL_COUNTS.contains(&count) => {
                replay_probe_worker(count, std::path::Path::new(path))
            }
            _ => usage(),
        },
        Some("model") => match (
            size(arguments.get(1)),
            size(arguments.get(2)),
            size(arguments.get(3)),
        ) {
            (Some(types), Some(depth), Some(members)) => {
                probe_model(ModelShape { types, depth }, members)
            }
            _ => usage(),
        },
        Some("model-widening") => match (arguments.get(1), size(arguments.get(2))) {
            (Some(mode), Some(types)) => probe_model_widening(mode, types),
            _ => usage(),
        },
        Some("mc") => match arguments.get(1) {
            Some(axis) => match size_lists(&arguments[2..]) {
                Ok((sizes, rest)) if rest.is_empty() => probe_axis(axis, &sizes, parser.context()),
                Ok(_) => usage(),
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::FAILURE
                }
            },
            None => usage(),
        },
        #[cfg(feature = "heap-probe")]
        Some("mc-heap") => match (
            arguments.get(1).map(String::as_str),
            size(arguments.get(2)),
            size(arguments.get(3)),
        ) {
            (Some(axis @ ("safety" | "liveness")), Some(objects), Some(values)) => {
                probe_mc_heap(axis, objects, values, parser.context())
            }
            _ => usage(),
        },
        Some("mc-identity-probe") => match (
            arguments.get(1).map(String::as_str),
            size(arguments.get(2)),
            size(arguments.get(3)),
        ) {
            (Some(axis), Some(objects), Some(values))
                if arguments.len() == 4 || (arguments.len() == 5 && arguments[4] == "--json") =>
            {
                #[cfg(feature = "engine-probe")]
                {
                    match mc::run_identity_probe(axis, objects, values, parser.context()) {
                        Ok((work, counts)) if arguments.len() == 5 => {
                            use fsl_bench::run_record::{Metric, WorkCounters};

                            let mut counters = WorkCounters::from_explicit_engine_probe(counts);
                            let graph_edges =
                                matches!(axis, "state_graph" | "state_graph_symmetric");
                            let candidate_edge_counts = if graph_edges {
                                counters.distinct_states = Metric::Observed { value: work.states };
                                counters.edges = Metric::Observed { value: work.edges };
                                Metric::Observed {
                                    value: serde_json::json!({
                                        "completed_candidate_budget_uses": counts.completed_candidate_budget_uses,
                                        "emitted_successors": counts.generated_successors,
                                        "retained_graph_edges": work.edges,
                                    }),
                                }
                            } else {
                                Metric::NotApplicable {
                                    reason: "this axis has no directly comparable retained graph edge count".to_owned(),
                                }
                            };
                            write_census(&serde_json::json!({
                                "schema": "fsl-bench/prepared-identity-work",
                                "version": 1,
                                "axis": axis,
                                "objects": objects,
                                "values": values,
                                "candidate_edge_counts": candidate_edge_counts,
                                "work": counters,
                                "width_overflow_at": counts.successor_widths.len() - 1,
                            }))
                        }
                        Ok((work, counts)) => {
                            println!("mc_identity axis={axis} objects={objects} values={values} states={} edges={} key_bytes={} counts={counts:?}", work.states, work.edges, work.key_bytes);
                            ExitCode::SUCCESS
                        }
                        Err(error) => {
                            eprintln!("{error}");
                            ExitCode::FAILURE
                        }
                    }
                }
                #[cfg(not(feature = "engine-probe"))]
                {
                    let _ = (axis, objects, values);
                    eprintln!("enable engine-probe for identity counters");
                    ExitCode::from(2)
                }
            }
            _ => usage(),
        },
        Some("mc-engine-probe") => match (
            arguments.get(1).map(String::as_str),
            size(arguments.get(2)),
            size(arguments.get(3)),
        ) {
            (
                Some(
                    axis @ ("safety"
                    | "safety_fingerprint64"
                    | "safety_spill"
                    | "safety_fingerprint64_spill"
                    | "liveness"),
                ),
                Some(objects),
                Some(values),
            ) => {
                #[cfg(feature = "engine-probe")]
                {
                    probe_engine_mc(axis, objects, values, parser.context())
                }
                #[cfg(not(feature = "engine-probe"))]
                {
                    let _ = (axis, objects, values);
                    eprintln!("enable the `engine-probe` feature for model-check counters");
                    ExitCode::from(2)
                }
            }
            _ => usage(),
        },
        Some("mc-named-probe") => match (
            arguments.get(1).map(String::as_str),
            size(arguments.get(2)),
            size(arguments.get(3)),
        ) {
            (Some(axis @ ("safety" | "liveness")), Some(objects), Some(values)) => {
                #[cfg(feature = "handoff-allocation")]
                {
                    probe_named_mc(axis, objects, values, parser.context())
                }
                #[cfg(not(feature = "handoff-allocation"))]
                {
                    let _ = (axis, objects, values);
                    eprintln!("enable the `handoff-allocation` feature for named engine probes");
                    ExitCode::from(2)
                }
            }
            _ => usage(),
        },
        Some("mc-named-probe-suite") if arguments.len() == 1 => {
            #[cfg(feature = "handoff-allocation")]
            {
                probe_named_mc_suite(parser.context())
            }
            #[cfg(not(feature = "handoff-allocation"))]
            {
                eprintln!("enable the `handoff-allocation` feature for named engine probes");
                ExitCode::from(2)
            }
        }
        Some("mc-marginal") => match arguments.get(1) {
            Some(axis) => probe_marginal(axis, &arguments[2..], parser.context()),
            None => usage(),
        },
        _ => usage(),
    }
}
