// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run one public Analyze request through canonical output for QSL-5140.
//!
//! Launch a fresh process for each sample. Keep wall, heap and phase probes
//! separate. The output file holds the complete native result.

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use filament_exact::{Bounds, Cancel, Stop, StorageBudget};
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{AnalyzePhaseObservation, ClaimItem, DispositionDiagnostic};
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, CommandLimits, RunLimits};
use fsl_foundation::Setting;
use fsl_route::routing::RouteDisposition;
use fsl_route::CandidateOutcome;
use ix_trace_rs::string_edge;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

type ProbeError = Box<dyn Error>;

#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
enum Mode {
    Wall,
    Heap,
    Phases,
}

struct Options {
    mode: Mode,
    request: PathBuf,
    output: PathBuf,
    deadline: Option<u64>,
    tank_traces: Option<u64>,
}

const USAGE: &str =
    "qsl-5140-probe <wall|heap|phases> <request.json> <output.json> [--deadline-ms N] [--tank-traces 8|32|128]";

#[string_edge]
fn options() -> Result<Options, ProbeError> {
    let mut args = std::env::args_os().skip(1);
    let mode = match args.next().as_deref().and_then(|value| value.to_str()) {
        Some("wall") => Mode::Wall,
        Some("heap") => Mode::Heap,
        Some("phases") => Mode::Phases,
        _ => return Err(USAGE.into()),
    };
    let mut options = Options {
        mode,
        request: PathBuf::from(args.next().ok_or(USAGE)?),
        output: PathBuf::from(args.next().ok_or(USAGE)?),
        deadline: None,
        tank_traces: None,
    };
    while let Some(flag) = args.next() {
        let argument = args.next().ok_or(USAGE)?;
        let value = argument.to_str().ok_or(USAGE)?.parse()?;
        match flag.to_str() {
            Some("--deadline-ms") if options.deadline.is_none() => options.deadline = Some(value),
            Some("--tank-traces")
                if options.tank_traces.is_none() && matches!(value, 8 | 32 | 128) =>
            {
                options.tank_traces = Some(value);
            }
            _ => return Err(USAGE.into()),
        }
    }
    Ok(options)
}

/// Derive the three long Tank requests from the same published seed-7
/// sample. Keep the relative fixture tree and original source identities.
fn tank_request(template: &Path, scratch: &Path, traces: u64) -> Result<PathBuf, ProbeError> {
    let directory = template
        .parent()
        .ok_or("Tank request has no parent directory")?;
    let mut request: Value = serde_json::from_slice(&fs::read(template)?)?;
    let request_member = &mut request["request"];
    let item = request_member
        .get_mut("items")
        .and_then(Value::as_array_mut)
        .and_then(|items| match items.as_mut_slice() {
            [item] => Some(item),
            _ => None,
        })
        .ok_or("Tank fixture must have one simulation item")?;
    let simulation = item
        .get_mut("simulation")
        .and_then(Value::as_object_mut)
        .ok_or("Tank fixture has no simulation settings")?;
    if simulation.get("mode") != Some(&json!("sample")) || simulation.get("seed") != Some(&json!(7))
    {
        return Err("Tank fixture must be the published seed-7 sampled request".into());
    }
    simulation.insert("samples".to_owned(), json!(traces));
    simulation.insert("max_steps".to_owned(), json!(64));

    const MODEL: &str = "model/tank.semantic-ir.json";
    const RULES: &str = "rules/tank-simulate.fsl";
    const SNAPSHOT: &str = "data/tank-0.json";
    if request_member["models"][0]["source"]["file"] != format!("../{MODEL}")
        || request_member["program"]["source"]["file"] != format!("../{RULES}")
        || request_member["documents"][0]["file"] != format!("../{SNAPSHOT}")
    {
        return Err("Tank fixture does not name the published model, rules and snapshot".into());
    }

    for folder in ["requests", "model", "rules", "data"] {
        fs::create_dir(scratch.join(folder))?;
    }
    fs::copy(directory.join("..").join(MODEL), scratch.join(MODEL))?;
    fs::copy(directory.join("..").join(SNAPSHOT), scratch.join(SNAPSHOT))?;
    let rules = fs::read_to_string(directory.join("..").join(RULES))?;
    const BOUND: &str = "{ self.level <= 2 }";
    if rules.matches(BOUND).count() != 1 {
        return Err("Tank rules did not contain exactly one original level bound".into());
    }
    fs::write(
        scratch.join(RULES),
        rules.replacen(BOUND, "{ self.level <= 3 }", 1),
    )?;
    let path = scratch.join("requests").join("tank.json");
    fs::write(&path, serde_json::to_vec(&request)?)?;
    Ok(path)
}

struct Supported;

impl Negotiate for Supported {
    fn negotiate(
        &mut self,
        _: &ClaimItem,
        candidates: &CandidateOutcome,
        _: &Bounds,
        _: &StorageBudget,
        _: &Cancel,
    ) -> Result<(RouteDisposition, Option<DispositionDiagnostic>), Stop> {
        let candidate = match candidates {
            CandidateOutcome::Candidates(set) => match set.candidates() {
                [candidate] => Some(candidate),
                _ => None,
            },
            CandidateOutcome::UnknownBackend(_) => None,
        };
        Ok((
            candidate.map_or(RouteDisposition::Unsupported, |candidate| {
                RouteDisposition::Supported(candidate.clone())
            }),
            None,
        ))
    }
}

struct ResultOutput {
    bytes: Vec<u8>,
    exit: u8,
    phases: Vec<Value>,
    statistical_progress: Option<Vec<Value>>,
}

fn output(
    request: &Path,
    destination: &Path,
    limits: &CommandLimits,
    mode: Mode,
) -> Result<ResultOutput, ProbeError> {
    let mut phases = RefCell::new(Vec::new());
    let observe = |event: AnalyzePhaseObservation| {
        phases.borrow_mut().push(json!({
            "phase": format!("{:?}", event.phase),
            "elapsed_ns": event.elapsed.as_nanos(),
        }));
    };
    let cancel = Cancel::new();
    let result = if mode == Mode::Phases {
        command::with_analyze_execution_observing_phases(
            request,
            RunLimits::default(),
            limits,
            &mut Supported,
            Vec::new(),
            &ProviderOptions::default(),
            &cancel,
            &observe,
            |execution| execution.execute_observing_routes_and_phases(&mut |_| {}, &observe),
        )
        .and_then(std::convert::identity)
    } else {
        command::analyze_with_limits(
            request,
            RunLimits::default(),
            limits,
            &mut Supported,
            &cancel,
        )
    };
    let encoding = (mode == Mode::Phases).then(Instant::now);
    let (bytes, exit) = match result {
        Ok(run) => (run.value.to_bytes()?, run.exit_code),
        Err(error) => (
            fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())?,
            error.category().exit_code(),
        ),
    };
    if let Some(encoding) = encoding {
        phases.get_mut().push(json!({
            "phase": "Serialization",
            "elapsed_ns": encoding.elapsed().as_nanos(),
        }));
    }
    let writing = (mode == Mode::Phases).then(Instant::now);
    fs::write(destination, &bytes)?;
    if let Some(writing) = writing {
        phases.get_mut().push(json!({
            "phase": "OutputWrite",
            "elapsed_ns": writing.elapsed().as_nanos(),
        }));
    }
    Ok(ResultOutput {
        bytes,
        exit,
        phases: phases.into_inner(),
        statistical_progress: None,
    })
}

#[cfg(feature = "engine-probe")]
fn fraction(value: &filament_exact::Rational) -> Option<String> {
    let bounds = fsl_bench::route::bounds(fsl_bench::world::AMPLE);
    let storage = fsl_bench::route::builder();
    let numerator = value.numerator().to_decimal_text(&bounds, &storage).ok()?;
    let denominator = value
        .denominator()
        .to_decimal_text(&bounds, &storage)
        .ok()?;
    Some(format!("{}/{}", numerator.as_str(), denominator.as_str()))
}

#[cfg(feature = "engine-probe")]
fn statistical_basis(basis: &fsl_replay::statistical::StatisticalBasis) -> Value {
    use fsl_replay::statistical::StatisticalMethod;

    let (sample_unit, draw_unit) = match basis.method {
        StatisticalMethod::Regenerative { .. } => ("cycles_closed", "steps"),
        StatisticalMethod::Okamoto
        | StatisticalMethod::Sprt
        | StatisticalMethod::ClopperPearson => ("samples_counted", "samples_drawn"),
    };
    json!({
        "method": format!("{:?}", basis.method),
        "samples": basis.samples,
        "sample_unit": sample_unit,
        "draws": basis.draws,
        "draw_unit": draw_unit,
        "test_count": basis.tests,
        "delay_grid_bits": basis.delay_grid_bits,
        "confidence": {
            "alpha": fraction(basis.confidence.alpha()),
            "beta": fraction(basis.confidence.beta()),
            "iota": fraction(basis.confidence.indifference()),
            "alpha_per_test": fraction(&basis.alpha_per_test),
            "beta_per_test": fraction(&basis.beta_per_test),
            "coverage": format!("{:?}", basis.coverage),
        },
    })
}

#[cfg(feature = "engine-probe")]
fn statistical_outcome(outcome: &fsl_replay::statistical::StatisticalOutcome) -> Value {
    use fsl_replay::statistical::StatisticalOutcome;

    let (mut progress, provenance) = match outcome {
        StatisticalOutcome::Completed(verdict) => {
            let tests: Vec<_> = verdict
                .tests
                .iter()
                .map(|test| {
                    json!({
                        "index": test.index,
                        "samples": test.samples,
                        "draws": test.draws,
                        "decision": format!("{:?}", test.decision),
                        "estimate": test.estimate.as_ref().and_then(fraction),
                    })
                })
                .collect();
            (
                json!({
                    "status": "completed",
                    "basis": statistical_basis(&verdict.basis),
                    "decision": format!("{:?}", verdict.decision),
                    "estimate": verdict.estimate.as_ref().and_then(fraction),
                    "tests": tests,
                }),
                &verdict.provenance,
            )
        }
        StatisticalOutcome::Stopped {
            stop,
            partial,
            provenance,
        } => (
            json!({
                "status": "stopped",
                "basis": statistical_basis(partial),
                "stop": format!("{stop:?}"),
            }),
            provenance,
        ),
        StatisticalOutcome::Unsupported { cause, provenance } => (
            json!({"status": "unsupported", "cause": format!("{cause:?}")}),
            provenance,
        ),
    };
    let trace_ranges: Vec<_> = provenance
        .tests
        .iter()
        .map(|test| {
            json!({
                "index": test.index,
                "initial_state": test.initial,
                "first_trace": test.traces.first,
                "stride": test.traces.step,
                "trace_count": test.traces.count,
            })
        })
        .collect();
    progress["seed"] = json!(provenance.seed);
    progress["trace_ranges"] = json!(trace_ranges);
    progress
}

fn run_with_measurement(
    options: &Options,
    run: impl FnOnce() -> Result<ResultOutput, ProbeError>,
) -> Result<(ResultOutput, Value), ProbeError> {
    if options.mode == Mode::Heap {
        return heap_sample(run);
    }
    #[cfg(feature = "engine-probe")]
    if options.mode == Mode::Phases {
        use fsl_analyze::analyze::statistical_probe::{
            with_statistical_progress_observer, Progress,
        };
        use std::rc::Rc;

        let observations = Rc::new(RefCell::new(Vec::new()));
        let captured = Rc::clone(&observations);
        let mut result = with_statistical_progress_observer(
            move |index, progress| {
                let mut value = match progress {
                    Progress::Native {
                        outcome,
                        output_refusal,
                    } => {
                        let mut value = statistical_outcome(outcome);
                        value["output_refusal"] =
                            json!(output_refusal.map(|fault| format!("{fault:?}")));
                        value
                    }
                    Progress::WitnessStop { outcome, stop } => {
                        let mut value = statistical_outcome(outcome);
                        value["witness_stop"] = json!(format!("{stop:?}"));
                        value
                    }
                    Progress::Refused {
                        samples,
                        draws,
                        tests,
                        confidence,
                        alpha_per_test,
                        beta_per_test,
                        refusal,
                    } => json!({
                        "status": "refused",
                        "samples": samples,
                        "draws": draws,
                        "test_count": tests,
                        "confidence": {
                            "alpha": fraction(confidence.alpha()),
                            "beta": fraction(confidence.beta()),
                            "iota": fraction(confidence.indifference()),
                            "alpha_per_test": fraction(alpha_per_test),
                            "beta_per_test": fraction(beta_per_test),
                        },
                        "refusal": format!("{refusal:?}"),
                    }),
                };
                value["request_index"] = json!(index.get());
                captured.borrow_mut().push(value);
            },
            run,
        )?;
        result.statistical_progress = Some(std::mem::take(&mut *observations.borrow_mut()));
        return Ok((result, Value::Null));
    }
    Ok((run()?, Value::Null))
}

fn heap_sample(
    run: impl FnOnce() -> Result<ResultOutput, ProbeError>,
) -> Result<(ResultOutput, Value), ProbeError> {
    #[cfg(feature = "heap-probe")]
    {
        let mut result = None;
        let allocation = allocation_counter::measure(|| result = Some(run()));
        let output = result.ok_or("heap observation did not execute Analyze")??;
        Ok((
            output,
            json!({
                "calling_thread_calls": allocation.count_total,
                "calling_thread_bytes_total": allocation.bytes_total,
                "calling_thread_peak_net_live_bytes": allocation.bytes_max,
            }),
        ))
    }
    #[cfg(not(feature = "heap-probe"))]
    {
        let _ = run;
        Err("heap mode requires the heap-probe feature".into())
    }
}

fn item_summary(item: &Value) -> Value {
    let verdict = item
        .pointer("/record/verdict")
        .or_else(|| item.get("verdict"));
    let traces = item.get("traces").and_then(Value::as_array);
    let trace_counts = traces.map(|traces| {
        traces
            .iter()
            .map(|trace| {
                json!({
                    "trace_index": trace.get("trace_index"),
                    "seed": trace.get("seed"),
                    "states": trace.get("states").and_then(Value::as_array).map(Vec::len),
                    "steps": trace.get("steps").and_then(Value::as_array).map(Vec::len),
                })
            })
            .collect::<Vec<_>>()
    });
    let total = |field: &str| {
        traces?.iter().try_fold(0_usize, |count, trace| {
            count.checked_add(trace.get(field)?.as_array()?.len())
        })
    };
    let reported = |pointer: &str| verdict.and_then(|value| value.pointer(pointer));
    json!({
        "request_index": item.get("request_index"),
        "category": item.get("category"),
        "backend": item.pointer("/record/backend"),
        "result": item.pointer("/record/result"),
        "stop": item.pointer("/record/cause/stop").or_else(|| item.pointer("/record/cause")).or_else(|| item.get("cause")),
        "samples": reported("/basis/samples"),
        "draws": reported("/basis/draws"),
        "confidence": reported("/basis/confidence"),
        "decision": reported("/decision"),
        "estimate": reported("/estimate"),
        "tests": reported("/tests"),
        "trace_count": traces.map(Vec::len),
        "trace_state_count": total("states"),
        "trace_step_count": total("steps"),
        "traces": trace_counts,
        "findings": item.get("findings").and_then(Value::as_array).map(Vec::len),
        "coverage": item.get("coverage"),
    })
}

fn main() -> Result<(), ProbeError> {
    let options = options()?;
    let scratch = options
        .tank_traces
        .map(|_| tempfile::tempdir())
        .transpose()?;
    let variant = match (&scratch, options.tank_traces) {
        (Some(scratch), Some(traces)) => {
            Some(tank_request(&options.request, scratch.path(), traces)?)
        }
        _ => None,
    };
    let request = variant.as_deref().unwrap_or(&options.request);
    let mut limits = CommandLimits::analyze();
    if let Some(milliseconds) = options.deadline {
        limits.set(Setting::EvaluationDeadlineMs, milliseconds)?;
    }
    let start = Instant::now();
    let run = || output(request, &options.output, &limits, options.mode);
    let (result, heap) = run_with_measurement(&options, run)?;
    let wall_ns = start.elapsed().as_nanos();
    let peak_rss_kib = fsl_bench::rss::peak_rss_kib();
    let document: Value = serde_json::from_slice(&result.bytes)?;
    let items = document
        .get("items")
        .and_then(Value::as_array)
        .map(|items| items.iter().map(item_summary).collect::<Vec<_>>());
    println!(
        "{}",
        json!({
            "request": options.request,
            "mode": options.mode,
            "requested_tank_traces": options.tank_traces,
            "deadline_override_ms": options.deadline,
            "exit": result.exit,
            "category": document.get("category"),
            "diagnostics": document.get("diagnostics"),
            "wall_ns": wall_ns,
            "peak_rss_kib": peak_rss_kib,
            "output_bytes": result.bytes.len(),
            "output_sha256": format!("{:x}", Sha256::digest(&result.bytes)),
            "heap": heap,
            "phases": result.phases,
            "statistical_progress": result.statistical_progress,
            "items": items,
        })
    );
    Ok(())
}
