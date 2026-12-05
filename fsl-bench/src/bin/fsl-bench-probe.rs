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
//! fsl-bench-probe mc-marginal <axis> <small...> -- <large...>  # marginal bytes per state
//! fsl-bench-probe package <emit|read|replay/request> <timed-model-count> # isolated package probe
//! fsl-bench-probe package emit <count> --output-package <path> # byte verification only
//! fsl-bench-probe package emit-phases <count> <expected-package> # emission-probe attribution
//! fsl-bench-probe timed-idle-tail <pieces> # one invariant flat-tail sample run
//! ```
//!
//! `check` measures one input per process because peak RSS is process-wide
//! and monotone (`fsl_bench::rss`); run it once per size.

use std::num::NonZeroUsize;
use std::process::{Command, ExitCode};
use std::time::Instant;

use fsl_bench::check::{self, call_head, completed_with_five, linked_chain};
use fsl_bench::mc::{self, AxisError, Work};
use fsl_bench::model::{self, ModelShape};
use fsl_bench::package;
use fsl_bench::parse::{self, ParseOutcome, ParseSession};
use fsl_bench::rss::peak_rss_kib;
use fsl_bench::timed_idle;
use fsl_cst::ParserContext;
use fsl_eval::simulation::model::ModelSystem;
use fsl_semantics::model::domain_package::DomainPackageRecord;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::population::AdmissionOutcome;
use ix_trace_rs::{implements, string_edge};

/// The parser volume sizes the probe reports (functions per source).
const VOLUME_SIZES: [usize; 6] = [100, 500, 1_000, 2_000, 3_000, 4_000];

fn usage() -> ExitCode {
    eprintln!(
        "usage: fsl-bench-probe parse | cst | check <chain|independent|self-recursive|text-cluster|deep-wide|deep-wide-chain> <N> | eval <N> | timed-idle-tail <pieces> | model <types> <depth> <members> | model-widening <normalize|assemble> <types> | mc <axis> <sizes...> | mc-engine-probe <safety|liveness> <objects> <values> | mc-marginal <axis> <sizes...> -- <sizes...> | package <emit|read|replay/request> <timed-model-count> [--output-package <path> (emit byte verification only)] | package emit-phases <count> <expected-package> (emission-probe attribution only)"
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
    println!(
        "eval frames={functions} wall_us={:.1} completed_with_five={} peak_rss_kib={}",
        elapsed.as_secs_f64() * 1e6,
        completed_with_five(&evaluation),
        rss()
    );
    ExitCode::SUCCESS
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
    let read_identity =
        fsl_semantics::library::LibraryName::new("package").expect("benchmark library identity");
    let read_limits = package::read_limits();
    let witness_supplier = fsl_package::SourceWitnessSupplier::new(&fixture.emission);
    let started = Instant::now();
    let parse_calls: Option<u64> = None;
    let checked_package = fixture.checked.package();
    let succeeded = match axis {
        PackageAxis::Emit => fsl_package::emit_package(
            checked_package,
            |location| checked_package.graph().region(location),
            package::emit_limits(),
        )
        .is_ok(),
        PackageAxis::Read => fsl_package::read_evaluation_emission(
            checked_package,
            &fixture.emission,
            read_identity,
            &fixture.packages,
            read_limits,
            package::emit_limits(),
            witness_supplier,
        )
        .is_ok(),
    };
    let elapsed_ms = started.elapsed().as_secs_f64() * 1e3;
    let peak_rss = rss();
    let parse_calls =
        parse_calls.map_or_else(|| "unavailable".to_owned(), |calls| calls.to_string());
    println!(
        "axis={axis} M={count} wall_ms={elapsed_ms:.6} peak_rss_kib={peak_rss} parse_calls_per_source_document={parse_calls} source_documents=1 succeeded={succeeded}"
    );
    if succeeded {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Retain the actual returned emission for byte comparison. Its API-return
/// timing excludes result destruction and is not a performance sample.
#[implements("NFR-141-AC-1")]
fn probe_package_emission_artifact(count: usize, path: &std::path::Path) -> ExitCode {
    let fixture = match package::fixture(count) {
        Ok(fixture) => fixture,
        Err(error) => {
            eprintln!("package fixture refused: {error}");
            return ExitCode::FAILURE;
        }
    };
    let checked = fixture.checked.package();
    let started = Instant::now();
    let result = fsl_package::emit_package(
        checked,
        |location| checked.graph().region(location),
        package::emit_limits(),
    );
    let elapsed_ms = started.elapsed().as_secs_f64() * 1e3;
    let peak_rss = rss();
    let emission = match result {
        Ok(emission) => emission,
        Err(error) => {
            eprintln!("package artifact emission refused: {error:?}");
            return ExitCode::FAILURE;
        }
    };
    if let Err(error) = write_package_artifact(path, &emission) {
        eprintln!("write package artifact {}: {error}", path.display());
        return ExitCode::FAILURE;
    }
    println!(
        "axis=package/emit-artifact M={count} wall_ms={elapsed_ms:.6} peak_rss_kib={peak_rss} measurement_basis=api-return-verification-only succeeded=true package_bytes_path={}",
        path.display()
    );
    ExitCode::SUCCESS
}

#[implements("NFR-141-AC-1")]
fn write_package_artifact(
    path: &std::path::Path,
    emission: &fsl_package::Emission,
) -> std::io::Result<()> {
    let mut file = std::fs::File::create_new(path)?;
    std::io::Write::write_all(&mut file, emission.package().bytes())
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
        Ok(output) if output.status.success() => {}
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
    let request = match package::replay_request(&fixture, &unit, &invocation) {
        Ok(request) => request,
        Err(error) => {
            eprintln!("replay request refused: {error}");
            return ExitCode::FAILURE;
        }
    };
    match package::write_replay_probe_artifact(path, &request) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("prepare replay probe artifact: {error}");
            ExitCode::FAILURE
        }
    }
}

fn replay_probe_worker(count: usize, path: &std::path::Path) -> ExitCode {
    let request = match package::read_replay_probe_artifact(path) {
        Ok(request) => request,
        Err(error) => {
            eprintln!("replay probe request reconstruction failed: {error}");
            return ExitCode::FAILURE;
        }
    };
    let limits = fsl_replay::ReplayLimits::default().with_input_bytes(1 << 30);
    let packages = match package::packages_for_request(&request) {
        Ok(packages) => packages,
        Err(error) => {
            eprintln!("replay model-package intake failed: {error}");
            return ExitCode::FAILURE;
        }
    };
    let started = Instant::now();
    #[cfg(feature = "counters")]
    let (result, parse_calls) =
        fsl_bench::counters::replay_with_parse_calls(request, &packages, limits);
    #[cfg(not(feature = "counters"))]
    let (result, parse_calls) = (fsl_replay::replay(request, &packages, limits), 0_u64);
    let row = package::ReplayProbeRow {
        count,
        wall_ms: started.elapsed().as_secs_f64() * 1e3,
        peak_rss_kib: peak_rss_kib(),
        parse_calls_per_source_document: parse_calls,
        source_documents: 1,
        succeeded: result.is_ok(),
    };
    println!("{row}");
    if row.peak_rss_kib.is_none() {
        eprintln!("replay/request requires a numeric peak RSS measurement");
        return ExitCode::FAILURE;
    }
    if row.succeeded {
        ExitCode::SUCCESS
    } else {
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
        AdmissionOutcome::Admitted(binding) => {
            println!("model.admit members={}", binding.members().len());
        }
        other => println!("model.admit not admitted: {other:?}"),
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
    let limits = fsl_cst::Limits::default()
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
            let system =
                ModelSystem::new(world.simulation()).map_err(|e| AxisError(format!("{e:?}")))?;
            timed(&mut || mc::run_encode(&system))
        }
        "sample" => {
            let epsilon = u32::try_from(at(0)?).map_err(|e| AxisError(e.to_string()))?;
            let world = mc::service(epsilon, parser)?;
            timed(&mut || mc::run_sample(&world, 1))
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
                "mc_engine axis={axis} atoms=2 atom_evaluations={atom_evaluations} atom_evaluations_per_product_state={} safety_atom_evaluations={} liveness_atom_evaluations={} raw_liveness_expansions={} expansions_per_distinct_model_key={} product_states={} distinct_model_keys={} fingerprint_key_inputs={} stored_state_bytes={} stored_identity_bytes={} non_identity_charged_bytes={}",
                per_product_state.map_or_else(|| "n/a".to_owned(), |value| format!("{value:.3}")),
                counts.safety_atom_evaluations,
                counts.liveness_atom_evaluations,
                counts.raw_liveness_expansions,
                per_model_key.map_or_else(|| "n/a".to_owned(), |value| format!("{value:.3}")),
                counts.product_states,
                counts.distinct_model_keys,
                counts.fingerprint_key_inputs,
                counts.stored_state_bytes,
                counts.stored_identity_bytes,
                counts.stored_state_bytes.saturating_sub(counts.stored_identity_bytes),
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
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
        "states={} edges={} samples={} key_bytes={} fingerprint_key_inputs={} stored_state_bytes={} states_per_s={:.1} edges_per_s={:.1} samples_per_s={:.1}",
        work.states,
        work.edges,
        work.samples,
        work.key_bytes,
        work.fingerprint_key_inputs,
        work.stored_state_bytes,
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
        Some("package") => match (arguments.get(1).map(String::as_str), size(arguments.get(2))) {
            (Some("emit"), Some(count)) if count > 0 => {
                match arguments.get(3).map(String::as_str) {
                    None => probe_package("emit", count),
                    Some("--output-package") if arguments.len() == 5 => {
                        probe_package_emission_artifact(count, std::path::Path::new(&arguments[4]))
                    }
                    _ => usage(),
                }
            }
            (Some("read"), Some(count)) if count > 0 => probe_package("read", count),
            (Some("emit-phases"), Some(count)) if count > 0 && arguments.len() == 4 => {
                #[cfg(feature = "emission-probe")]
                {
                    emission_attribution::run(count, std::path::Path::new(&arguments[3]))
                }
                #[cfg(not(feature = "emission-probe"))]
                {
                    eprintln!("enable emission-probe for separate emission attribution");
                    ExitCode::from(2)
                }
            }
            (Some("replay/request"), Some(count)) if package::MODEL_COUNTS.contains(&count) => {
                probe_package("replay/request", count)
            }
            _ => usage(),
        },
        Some("package-fixture-worker") => match (size(arguments.get(1)), arguments.get(2)) {
            (Some(count), Some(path)) if package::MODEL_COUNTS.contains(&count) => {
                prepare_replay_probe_artifact(count, std::path::Path::new(path))
            }
            _ => usage(),
        },
        Some("package-replay-worker") => match (size(arguments.get(1)), arguments.get(2)) {
            (Some(count), Some(path)) if package::MODEL_COUNTS.contains(&count) => {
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
        Some("mc-identity-probe") => match (
            arguments.get(1).map(String::as_str),
            size(arguments.get(2)),
            size(arguments.get(3)),
        ) {
            (Some(axis), Some(objects), Some(values)) => {
                #[cfg(feature = "engine-probe")]
                {
                    match mc::run_identity_probe(axis, objects, values, parser.context()) {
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
        Some("mc-marginal") => match arguments.get(1) {
            Some(axis) => probe_marginal(axis, &arguments[2..], parser.context()),
            None => usage(),
        },
        _ => usage(),
    }
}

#[cfg(feature = "emission-probe")]
mod emission_attribution {
    use std::path::Path;
    use std::process::ExitCode;
    use std::time::Instant;

    use fsl_package::test_support::{
        DocumentNodeDiagnostics, EmitProbe, EmitProbeEvent, S4Phase, S4RetainedCounts,
        WriteIndexDiagnostics,
    };
    use ix_trace_rs::implements;

    #[derive(Default)]
    struct Observations {
        active: Vec<(S4Phase, Instant)>,
        completed: Vec<(S4Phase, u128)>,
        unmatched_finishes: Vec<S4Phase>,
        use_spend: Vec<(u64, u64)>,
        index: Option<WriteIndexDiagnostics>,
        document: Option<DocumentNodeDiagnostics>,
        retained: Option<S4RetainedCounts>,
    }

    impl EmitProbe for Observations {
        fn use_location_spend(&mut self, work: u64, storage: u64) {
            self.use_spend.push((work, storage));
        }

        fn event(&mut self, event: EmitProbeEvent<'_>) {
            match event {
                EmitProbeEvent::PhaseStarted(phase) => self.active.push((phase, Instant::now())),
                EmitProbeEvent::PhaseFinished(phase) => {
                    if let Some(index) = self.active.iter().rposition(|(held, _)| *held == phase) {
                        let (_, started) = self.active.remove(index);
                        self.completed.push((phase, started.elapsed().as_micros()));
                    } else {
                        self.unmatched_finishes.push(phase);
                    }
                }
                EmitProbeEvent::WriteIndexDiagnostics(value) => self.index = Some(value),
                EmitProbeEvent::DocumentNodeDiagnostics(value) => self.document = Some(value),
                EmitProbeEvent::RetainedCounts(value) => self.retained = Some(value),
                EmitProbeEvent::NodeIdSlotVisited
                | EmitProbeEvent::ReadIndexWork(_)
                | EmitProbeEvent::TypedGraph(_, _)
                | EmitProbeEvent::OperandNodeBuffer(_) => {}
            }
        }
    }

    #[implements("NFR-141-AC-1")]
    fn phase_parent(phase: S4Phase) -> Option<S4Phase> {
        match phase {
            S4Phase::PreLockSelection
            | S4Phase::PreLockWireNodes
            | S4Phase::PreLockTimedAssembly
            | S4Phase::PreLockModelRows
            | S4Phase::PreLockClaimsProfiles => Some(S4Phase::PreLockGraphTemporal),
            S4Phase::PreLockTimedRekey => Some(S4Phase::PreLockTimedAssembly),
            S4Phase::ProducerIdentityMap
            | S4Phase::ProducerTemporalRows
            | S4Phase::ProducerClaimNames
            | S4Phase::ProducerEqualityRows
            | S4Phase::ProducerCheckedTermData => Some(S4Phase::ProducerTemporalClaimTerm),
            S4Phase::RetainedSummary
            | S4Phase::RetainedDisposition
            | S4Phase::RetainedEmissionAssembly
            | S4Phase::RetainedIdentitySelection => Some(S4Phase::RetainedPostEncode),
            S4Phase::PreLockGraphTemporal
            | S4Phase::Lock
            | S4Phase::Inspection
            | S4Phase::Index
            | S4Phase::ProducerTemporalClaimTerm
            | S4Phase::SourceRequirementOperand
            | S4Phase::FinalEncode
            | S4Phase::RetainedPostEncode => None,
        }
    }

    /// Observe the existing shared emitter route, keeping its extra wrapper
    /// and observer overhead separate from ordinary performance samples.
    #[implements("NFR-141-AC-1")]
    pub(super) fn run(count: usize, expected_path: &Path) -> ExitCode {
        let expected = match std::fs::read(expected_path) {
            Ok(bytes) => bytes,
            Err(error) => {
                eprintln!("read expected package {}: {error}", expected_path.display());
                return ExitCode::FAILURE;
            }
        };
        let fixture = match fsl_bench::package::fixture(count) {
            Ok(fixture) => fixture,
            Err(error) => {
                eprintln!("package fixture refused: {error}");
                return ExitCode::FAILURE;
            }
        };
        let package = fixture.checked.package();
        if !package.graph().protocol_order().is_empty() {
            eprintln!("emission attribution requires the fixture to contain no protocols");
            return ExitCode::FAILURE;
        }
        let mut observations = Observations::default();
        let started = Instant::now();
        let result = fsl_package::emit_checked_with_protocol_results_and_temporal_selections_and_cancel_with_probe(
            package,
            &[],
            &filament_exact::Cancel::new(),
            fsl_bench::package::emit_limits(),
            &mut observations,
        );
        let api_return_us = started.elapsed().as_micros();
        let returned = match result {
            Ok(returned) => returned,
            Err(error) => {
                eprintln!("observed package emission refused: {error:?}");
                return ExitCode::FAILURE;
            }
        };
        let Some(emission) = returned.emission() else {
            eprintln!("the no-protocol fixture must return its package emission");
            return ExitCode::FAILURE;
        };
        if !returned.results().is_empty() || emission.package().bytes() != expected {
            eprintln!("observed emission differs from the saved ordinary-baseline package");
            return ExitCode::FAILURE;
        }
        let drop_started = Instant::now();
        drop(returned);
        let result_drop_us = drop_started.elapsed().as_micros();
        println!(
            "axis=package/emit-phases M={count} measurement_basis=instrumented-attribution-only api_return_us={api_return_us} result_drop_us={result_drop_us} bytes_match=true no_protocols=true"
        );
        for (phase, elapsed_us) in &observations.completed {
            let parent = phase_parent(*phase);
            println!("emission_phase M={count} phase={phase:?} elapsed_us={elapsed_us} timing=inclusive parent={parent:?}");
        }
        for phase in &observations.unmatched_finishes {
            println!("emission_phase M={count} phase={phase:?} unmatched_finish=true");
        }
        for (phase, _) in &observations.active {
            println!("emission_phase M={count} phase={phase:?} unmatched_start=true");
        }
        for (index, (work, storage)) in observations.use_spend.iter().enumerate() {
            println!("emission_use_checkpoint M={count} checkpoint={index} work={work} storage={storage}");
        }
        println!(
            "emission_counts M={count} index={:?} document={:?} retained={:?}",
            observations.index, observations.document, observations.retained
        );
        ExitCode::SUCCESS
    }

    #[cfg(test)]
    mod tests {
        use super::{phase_parent, EmitProbe, EmitProbeEvent, Observations, S4Phase};
        use ix_trace_rs::trace;

        #[trace("NFR-141-AC-1")]
        #[test]
        fn phase_observer_preserves_unmatched_events_without_a_duration() {
            let mut observer = Observations::default();
            assert!(!observer.repeated_operand_rewrite());
            assert!(!observer.repeated_read_index_rewrite());
            assert!(!observer.repeated_compile_index_rewrites());
            observer.event(EmitProbeEvent::PhaseStarted(S4Phase::PreLockGraphTemporal));
            observer.event(EmitProbeEvent::PhaseStarted(S4Phase::PreLockSelection));
            observer.event(EmitProbeEvent::PhaseFinished(S4Phase::PreLockSelection));
            observer.event(EmitProbeEvent::PhaseFinished(S4Phase::PreLockGraphTemporal));
            observer.event(EmitProbeEvent::PhaseFinished(S4Phase::RetainedDisposition));
            observer.use_location_spend(3, 5);
            assert!(observer.active.is_empty());
            assert_eq!(observer.completed.len(), 2);
            assert_eq!(observer.completed[0].0, S4Phase::PreLockSelection);
            assert_eq!(observer.completed[1].0, S4Phase::PreLockGraphTemporal);
            assert_eq!(
                phase_parent(S4Phase::PreLockSelection),
                Some(S4Phase::PreLockGraphTemporal)
            );
            assert_eq!(
                phase_parent(S4Phase::PreLockTimedRekey),
                Some(S4Phase::PreLockTimedAssembly)
            );
            assert_eq!(
                phase_parent(S4Phase::RetainedDisposition),
                Some(S4Phase::RetainedPostEncode)
            );
            assert_eq!(phase_parent(S4Phase::PreLockGraphTemporal), None);
            assert_eq!(observer.unmatched_finishes, [S4Phase::RetainedDisposition]);
            assert_eq!(observer.use_spend, [(3, 5)]);
        }
    }
}

#[cfg(test)]
mod package_artifact_tests {
    use super::{probe_package_emission_artifact, write_package_artifact, ExitCode};
    use ix_trace_rs::trace;

    #[trace("NFR-141-AC-1")]
    #[test]
    fn artifact_probe_writes_exact_package_bytes_without_overwriting() {
        let directory = tempfile::tempdir().expect("an isolated artifact directory");
        let path = directory.path().join("package.json");
        assert_eq!(probe_package_emission_artifact(1, &path), ExitCode::SUCCESS);
        let expected = fsl_bench::package::fixture(1).expect("the same checked fixture");
        let actual = std::fs::read(&path).expect("the returned package was written");
        assert_eq!(actual, expected.emission.package().bytes());
        let refused = write_package_artifact(&path, &expected.emission)
            .expect_err("an existing baseline artifact must be preserved");
        assert_eq!(refused.kind(), std::io::ErrorKind::AlreadyExists);
        assert_eq!(std::fs::read(&path).unwrap(), actual);
    }
}
