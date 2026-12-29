// SPDX-License-Identifier: AGPL-3.0-or-later

use std::hint::black_box;
use std::time::{Duration, Instant};

use fsl_analyze::semantic_mutation::{
    run_bounded_with_domain_column, run_bounded_with_windows, DomainColumnDecline,
    DomainColumnRoute,
};
use fsl_command::semantic_mutation::CudaMutationWindows;
use fsl_eval::execution::Interpreter;

use super::*;

const PAIRS: usize = 11;
const PATHS: [&str; 4] = ["jit-serial", "native-serial", "jit-four", "native-four"];

/// The typed diagnostic has no terminal wire projection. Emit its public
/// result and accounting fields in identical form for every timed path.
fn emit(report: &CampaignReport<'_>) -> String {
    format!(
        "{:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}",
        report.original,
        report.domain,
        report.original_rows,
        report.original_stop,
        report.mutants,
        report.distinguishable,
        report.detected,
        report.sensitivity,
        report.work,
    )
}

/// Emit one raw baseline observation as an NDJSON row. The measured interval
/// ends when `emit` has produced the complete report string; construction and
/// writing of this outer evidence envelope are outside the interval.
fn emit_baseline_row(
    rows: usize,
    path: &str,
    round: Option<usize>,
    elapsed: Duration,
    setup: Duration,
    report: &str,
    matches_reference_report: bool,
) {
    let row = serde_json::json!({
        "schema": "fsl-semantic-mutation-baseline-observation/1",
        "qualification": "baseline_control_only_no_cpu_column_candidate",
        "scoring_status": "not_scored_baseline_control",
        "censor_status": "not_applicable_no_candidate_arm",
        "rows": rows,
        "path": path,
        "round": round,
        "sample": if round.is_some() { "warm" } else { "cold_or_initial_reference" },
        "source_setup_wall_ns_separate": setup.as_nanos(),
        "measured_wall_ns": elapsed.as_nanos(),
        "matches_reference_report": matches_reference_report,
        "measurement_scope": "request value construction through complete Debug report string creation; outer NDJSON serialization and stderr write excluded",
        "complete_debug_report_utf8": report,
        "complete_debug_report_bytes": report.len(),
    });
    eprintln!(
        "{}",
        serde_json::to_string(&row).expect("baseline row serializes")
    );
}

#[test]
#[ignore = "paired, same-host CPU measurement over checked FSL predicates"]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn paired_checked_campaign_cpu_measurement() {
    for rows in [11, 4_096] {
        measure(rows);
    }
}

fn measure(rows: usize) {
    let setup = Instant::now();
    let midpoint = rows / 2;
    let last = rows - 1;
    let domain = Domain {
        first: 0,
        last: i64::try_from(last).expect("measured domain fits an integer"),
    };
    let original = format!("x <= {midpoint}");
    let late = format!("x <= {midpoint} or x = {last}");
    let equal = format!("x < {}", midpoint + 1);
    let scenario = Scenario::with_domain(domain, &original, &["x <= 1", &late, &equal, &equal]);
    let mutants = scenario.variants();
    let fixed = [
        FixedCase {
            ordinal: 0,
            expected: true,
        },
        FixedCase {
            ordinal: midpoint,
            expected: true,
        },
        FixedCase {
            ordinal: last - 1,
            expected: false,
        },
    ];
    let ceilings = CampaignLimits {
        rows,
        proposals: 4 * rows + midpoint,
        native_calls: 5 * rows + 16,
        window_rows: 64,
        ..limits()
    };
    let setup = setup.elapsed();

    let observe = |path| {
        let started = Instant::now();
        let request = scenario.request(&mutants, &fixed);
        let report = match path {
            0 => run(request, &Jit, 1, ceilings),
            1 => run(request, &Interpreter, 1, ceilings),
            2 => run(request, &Jit, 4, ceilings),
            3 => run(request, &Interpreter, 4, ceilings),
            _ => unreachable!("a configured path"),
        }
        .expect("the checked campaign admits");
        let output = emit(black_box(&report));
        black_box(&output);
        (started.elapsed(), report, output)
    };

    let (first, reference, expected) = observe(1);
    emit_baseline_row(rows, PATHS[1], None, first, setup, &expected, true);
    assert_eq!(
        reference.mutants[0].disposition,
        Disposition::Stronger,
        "{reference:?}"
    );
    assert_eq!(
        reference.mutants[0]
            .semantic
            .original_only
            .as_ref()
            .unwrap()
            .ordinal,
        2
    );
    assert_eq!(reference.mutants[1].disposition, Disposition::Weaker);
    assert_eq!(
        reference.mutants[1]
            .semantic
            .mutant_only
            .as_ref()
            .unwrap()
            .ordinal,
        last
    );
    assert_eq!(reference.mutants[2].disposition, Disposition::Equivalent);
    assert_eq!(reference.mutants[3].disposition, Disposition::Unresolved);
    assert_eq!(reference.mutants[3].verified_rows, midpoint);
    assert_eq!(reference.sensitivity, Some((1, 2)));

    let mut warm = [[Duration::ZERO; PAIRS]; PATHS.len()];
    let mut cold = [Duration::ZERO; PATHS.len()];
    cold[1] = first;
    for path in [0, 2, 3] {
        let (elapsed, _, output) = observe(path);
        let matches_reference_report = output == expected;
        emit_baseline_row(
            rows,
            PATHS[path],
            None,
            elapsed,
            setup,
            &output,
            matches_reference_report,
        );
        assert!(matches_reference_report, "first {} report", PATHS[path]);
        cold[path] = elapsed;
    }
    for round in 0..PAIRS {
        for offset in 0..PATHS.len() {
            let path = (round + offset) % PATHS.len();
            let (elapsed, _, output) = observe(path);
            let matches_reference_report = output == expected;
            emit_baseline_row(
                rows,
                PATHS[path],
                Some(round),
                elapsed,
                setup,
                &output,
                matches_reference_report,
            );
            assert!(
                matches_reference_report,
                "paired round {round}, {} report",
                PATHS[path]
            );
            warm[path][round] = elapsed;
        }
    }
    eprintln!(
        "rows={rows} source_setup={setup:?} result_bytes={} work={:?}",
        expected.len(),
        reference.work
    );
    for (path, samples) in warm.iter().enumerate() {
        let mut sorted = *samples;
        sorted.sort_unstable();
        eprintln!(
            "{} first={:?} median={:?} pairs={samples:?}",
            PATHS[path],
            cold[path],
            sorted[PAIRS / 2],
        );
    }
}

fn run_domain_column<'p>(
    request: BoundedCampaign<'p>,
    limits: CampaignLimits,
    workspace_bytes: Option<u64>,
    bounds: &Bounds,
) -> fsl_analyze::semantic_mutation::DomainColumnCampaign<'p> {
    run_domain_column_with_backend(request, &Jit, 4, limits, workspace_bytes, bounds)
}

fn run_domain_column_with_backend<'p, B: ExecutionBackend>(
    request: BoundedCampaign<'p>,
    backend: &B,
    workers: usize,
    limits: CampaignLimits,
    workspace_bytes: Option<u64>,
    bounds: &Bounds,
) -> fsl_analyze::semantic_mutation::DomainColumnCampaign<'p>
where
    B::Prepared<'p>: Sync,
{
    let storage = StorageBudget::new(StorageClass::Retained, 64 * 1024 * 1024);
    run_bounded_with_domain_column(
        request,
        backend,
        workspace_bytes,
        CampaignResources {
            bounds,
            storage: &storage,
            limits,
            workers,
        },
    )
    .expect("the campaign admits on the unchanged report and scratch budget")
}

#[test]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn prepared_domain_column_preserves_exact_report_and_witnesses() {
    let scenario = Scenario::new(&["x <= 7", "x < 5"]);
    let mutants = scenario.variants();
    let baseline = run(scenario.request(&mutants, &FIXED), &Jit, 4, limits()).unwrap();
    let workspace_bytes = 64 * 1024;
    let bounds = Bounds::new(default_value_limits(), Cancel::new());
    let candidate = run_domain_column(
        scenario.request(&mutants, &FIXED),
        limits(),
        Some(workspace_bytes),
        &bounds,
    );

    assert_eq!(emit(&candidate.report), emit(&baseline));
    assert!(matches!(
        candidate.route,
        DomainColumnRoute::Used {
            rows: 11,
            column_call_rows: 33,
            ..
        }
    ));
    assert_eq!(
        candidate.report.mutants[0]
            .semantic
            .mutant_only
            .as_ref()
            .unwrap()
            .input,
        6
    );
    assert_eq!(
        candidate.report.mutants[1]
            .semantic
            .original_only
            .as_ref()
            .unwrap()
            .input,
        5
    );
    assert_eq!(candidate.report.sensitivity, Some((1, 2)));
}

#[test]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn refused_optional_column_workspace_falls_back_with_exact_report() {
    let scenario = Scenario::new(&["x <= 7", "x < 5"]);
    let mutants = scenario.variants();
    let baseline = run(scenario.request(&mutants, &FIXED), &Jit, 4, limits()).unwrap();
    let bounds = Bounds::new(default_value_limits(), Cancel::new());
    let candidate = run_domain_column(
        scenario.request(&mutants, &FIXED),
        limits(),
        Some(0),
        &bounds,
    );

    assert_eq!(emit(&candidate.report), emit(&baseline));
    assert_eq!(
        candidate.route,
        DomainColumnRoute::Fallback(DomainColumnDecline::Storage)
    );
}

#[test]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn cancelled_optional_column_falls_back_with_exact_stop_and_report() {
    let scenario = Scenario::new(&["x <= 7", "x < 5"]);
    let mutants = scenario.variants();
    let baseline_cancel = Cancel::new();
    baseline_cancel.cancel(filament_exact::CancelCause::Requested);
    let baseline_bounds = Bounds::new(default_value_limits(), baseline_cancel);
    let baseline_storage = StorageBudget::new(StorageClass::Retained, 64 * 1024 * 1024);
    let baseline = fsl_analyze::semantic_mutation::run_bounded(
        scenario.request(&mutants, &FIXED),
        &Jit,
        CampaignResources {
            bounds: &baseline_bounds,
            storage: &baseline_storage,
            limits: limits(),
            workers: 4,
        },
    )
    .unwrap();

    let candidate_cancel = Cancel::new();
    candidate_cancel.cancel(filament_exact::CancelCause::Requested);
    let candidate_bounds = Bounds::new(default_value_limits(), candidate_cancel);
    let candidate = run_domain_column(
        scenario.request(&mutants, &FIXED),
        limits(),
        Some(64 * 1024 * 1024),
        &candidate_bounds,
    );

    assert_eq!(emit(&candidate.report), emit(&baseline));
    assert_eq!(
        candidate.route,
        DomainColumnRoute::Fallback(DomainColumnDecline::Cancelled)
    );
}

const GPU_PATHS: [&str; 4] = [
    "jit-four",
    "native-four",
    "gpu-new-context",
    "gpu-resident-context",
];

struct TimedCampaign<'p> {
    elapsed: Duration,
    report: CampaignReport<'p>,
    encoded: String,
}

struct TimedDomainColumn<'p> {
    elapsed: Duration,
    report: CampaignReport<'p>,
    encoded: String,
    route: DomainColumnRoute,
}

fn observe_cpu<'p>(
    scenario: &'p Scenario,
    mutants: &'p [Mutant<'p>],
    fixed: &'p [FixedCase],
    limits: CampaignLimits,
    jit: bool,
) -> TimedCampaign<'p> {
    let started = Instant::now();
    let request = scenario.request(mutants, fixed);
    let report = if jit {
        run(request, &Jit, 4, limits)
    } else {
        run(request, &Interpreter, 4, limits)
    }
    .expect("the checked campaign admits");
    let encoded = emit(black_box(&report));
    black_box(&encoded);
    TimedCampaign {
        elapsed: started.elapsed(),
        report,
        encoded,
    }
}

fn observe_backend<'p, B: ExecutionBackend>(
    scenario: &'p Scenario,
    mutants: &'p [Mutant<'p>],
    fixed: &'p [FixedCase],
    limits: CampaignLimits,
    backend: &B,
    workers: usize,
) -> TimedCampaign<'p>
where
    B::Prepared<'p>: Sync,
{
    let started = Instant::now();
    let report = run(scenario.request(mutants, fixed), backend, workers, limits)
        .expect("the checked campaign admits");
    let encoded = emit(black_box(&report));
    black_box(&encoded);
    TimedCampaign {
        elapsed: started.elapsed(),
        report,
        encoded,
    }
}

fn observe_domain_column<'p>(
    scenario: &'p Scenario,
    mutants: &'p [Mutant<'p>],
    fixed: &'p [FixedCase],
    limits: CampaignLimits,
    workspace_bytes: u64,
) -> TimedDomainColumn<'p> {
    observe_domain_column_with_backend(scenario, mutants, fixed, limits, &Jit, 4, workspace_bytes)
}

fn observe_domain_column_with_backend<'p, B: ExecutionBackend>(
    scenario: &'p Scenario,
    mutants: &'p [Mutant<'p>],
    fixed: &'p [FixedCase],
    limits: CampaignLimits,
    backend: &B,
    workers: usize,
    workspace_bytes: u64,
) -> TimedDomainColumn<'p>
where
    B::Prepared<'p>: Sync,
{
    let started = Instant::now();
    let bounds = Bounds::new(default_value_limits(), Cancel::new());
    let candidate = run_domain_column_with_backend(
        scenario.request(mutants, fixed),
        backend,
        workers,
        limits,
        Some(workspace_bytes),
        &bounds,
    );
    let encoded = emit(black_box(&candidate.report));
    black_box(&encoded);
    TimedDomainColumn {
        elapsed: started.elapsed(),
        report: candidate.report,
        encoded,
        route: candidate.route,
    }
}

fn emit_column_pair_row(
    rows: usize,
    arm: &str,
    round: Option<usize>,
    elapsed: Duration,
    setup: Duration,
    report: &CampaignReport<'_>,
    encoded: &str,
    route: Option<DomainColumnRoute>,
    workspace_capacity_bytes: Option<u64>,
    matches_reference_report: bool,
) {
    let candidate_used = matches!(
        route,
        Some(DomainColumnRoute::Used { .. } | DomainColumnRoute::PartiallyUsed { .. })
    );
    let row = serde_json::json!({
        "schema": "fsl-semantic-mutation-column-observation/1",
        "qualification": "raw_candidate_measurement_not_qualified",
        "scoring_status": "not_scored",
        "censor_status": if matches!(route, Some(DomainColumnRoute::PartiallyUsed { .. })) {
            "partial_candidate_fallback"
        } else if route.is_some() && !candidate_used {
            "candidate_fallback_or_unused"
        } else if !matches_reference_report {
            "parity_mismatch"
        } else {
            "raw_only"
        },
        "rows": rows,
        "arm": arm,
        "round": round,
        "sample": if round.is_some() { "warm" } else { "cold_or_initial" },
        "source_setup_wall_ns_separate": setup.as_nanos(),
        "measured_wall_ns": elapsed.as_nanos(),
        "matches_reference_report": matches_reference_report,
        "candidate_used": candidate_used,
        "candidate_route": route.map(|route| format!("{route:?}")),
        "workspace_capacity_bytes": workspace_capacity_bytes,
        "work": {
            "possible": report.work.possible,
            "admitted": report.work.admitted,
            "attempted_rows": report.work.attempted,
            "executed_rows": report.work.executed,
            "committed_rows": report.work.committed,
            "native_calls": report.work.native_calls,
        },
        "measurement_scope": "request construction through complete Debug report string creation; source checking is separate; outer NDJSON encoding and stderr write excluded",
        "complete_debug_report_utf8": encoded,
        "complete_debug_report_bytes": encoded.len(),
    });
    eprintln!(
        "{}",
        serde_json::to_string(&row).expect("column observation row serializes")
    );
}

fn exact_report_match(
    reference: &CampaignReport<'_>,
    reference_bytes: &str,
    candidate: &CampaignReport<'_>,
    candidate_bytes: &str,
) -> bool {
    reference.original == candidate.original
        && reference.domain == candidate.domain
        && reference.original_rows == candidate.original_rows
        && reference.original_stop == candidate.original_stop
        && reference.mutants == candidate.mutants
        && reference.distinguishable == candidate.distinguishable
        && reference.detected == candidate.detected
        && reference.sensitivity == candidate.sensitivity
        && reference.work == candidate.work
        && reference_bytes == candidate_bytes
}

#[test]
#[ignore = "raw native-first 11-pair CPU candidate evidence; not a qualification claim"]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn paired_native_first_domain_column_candidate_measurement() {
    for rows in [11, 4_096] {
        if rows == 11 {
            measure_native_first_domain_column(rows, &Interpreter, 1, "native-serial");
        } else {
            measure_native_first_domain_column(rows, &Jit, 1, "jit-serial");
        }
    }
}

fn measure_native_first_domain_column<B: ExecutionBackend>(
    rows: usize,
    backend: &B,
    workers: usize,
    baseline_arm: &str,
) where
    for<'p> B::Prepared<'p>: Sync,
{
    let setup_started = Instant::now();
    let midpoint = rows / 2;
    let last = rows - 1;
    let domain = Domain {
        first: 0,
        last: i64::try_from(last).expect("measured domain fits an integer"),
    };
    let original = format!("x <= {midpoint}");
    let late = format!("x <= {midpoint} or x = {last}");
    let equal = format!("x < {}", midpoint + 1);
    let scenario = Scenario::with_domain(domain, &original, &["x <= 1", &late, &equal, &equal]);
    let mutants = scenario.variants();
    let fixed = [
        FixedCase {
            ordinal: 0,
            expected: true,
        },
        FixedCase {
            ordinal: midpoint,
            expected: true,
        },
        FixedCase {
            ordinal: last - 1,
            expected: false,
        },
    ];
    let limits = CampaignLimits {
        rows,
        proposals: 4 * rows + midpoint,
        native_calls: 5 * rows + 16,
        window_rows: 64,
        ..limits()
    };
    let setup = setup_started.elapsed();
    let workspace_bytes = 64 * 1024 * 1024;

    let reference_cold = observe_backend(&scenario, &mutants, &fixed, limits, backend, workers);
    let expected = reference_cold.encoded.clone();
    emit_column_pair_row(
        rows,
        baseline_arm,
        None,
        reference_cold.elapsed,
        setup,
        &reference_cold.report,
        &reference_cold.encoded,
        None,
        None,
        true,
    );
    let candidate_cold = observe_domain_column_with_backend(
        &scenario,
        &mutants,
        &fixed,
        limits,
        backend,
        workers,
        workspace_bytes,
    );
    let matches_reference = exact_report_match(
        &reference_cold.report,
        &expected,
        &candidate_cold.report,
        &candidate_cold.encoded,
    );
    emit_column_pair_row(
        rows,
        "domain-column",
        None,
        candidate_cold.elapsed,
        setup,
        &candidate_cold.report,
        &candidate_cold.encoded,
        Some(candidate_cold.route),
        Some(workspace_bytes),
        matches_reference,
    );
    assert!(matches_reference, "cold domain-column report differs");
    assert!(matches!(
        candidate_cold.route,
        DomainColumnRoute::Used { .. }
    ));

    let mut reference_samples = [Duration::ZERO; PAIRS];
    let mut candidate_samples = [Duration::ZERO; PAIRS];
    for round in 0..PAIRS {
        let reference_first = round % 2 == 0;
        if reference_first {
            let observed = observe_backend(&scenario, &mutants, &fixed, limits, backend, workers);
            let matches_reference = exact_report_match(
                &reference_cold.report,
                &expected,
                &observed.report,
                &observed.encoded,
            );
            emit_column_pair_row(
                rows,
                baseline_arm,
                Some(round),
                observed.elapsed,
                setup,
                &observed.report,
                &observed.encoded,
                None,
                None,
                matches_reference,
            );
            assert!(matches_reference, "round {round} baseline report differs");
            reference_samples[round] = observed.elapsed;

            let observed = observe_domain_column_with_backend(
                &scenario,
                &mutants,
                &fixed,
                limits,
                backend,
                workers,
                workspace_bytes,
            );
            let matches_reference = exact_report_match(
                &reference_cold.report,
                &expected,
                &observed.report,
                &observed.encoded,
            );
            emit_column_pair_row(
                rows,
                "domain-column",
                Some(round),
                observed.elapsed,
                setup,
                &observed.report,
                &observed.encoded,
                Some(observed.route),
                Some(workspace_bytes),
                matches_reference,
            );
            assert!(matches_reference, "round {round} column report differs");
            assert!(matches!(observed.route, DomainColumnRoute::Used { .. }));
            candidate_samples[round] = observed.elapsed;
        } else {
            let observed = observe_domain_column_with_backend(
                &scenario,
                &mutants,
                &fixed,
                limits,
                backend,
                workers,
                workspace_bytes,
            );
            let matches_reference = exact_report_match(
                &reference_cold.report,
                &expected,
                &observed.report,
                &observed.encoded,
            );
            emit_column_pair_row(
                rows,
                "domain-column",
                Some(round),
                observed.elapsed,
                setup,
                &observed.report,
                &observed.encoded,
                Some(observed.route),
                Some(workspace_bytes),
                matches_reference,
            );
            assert!(matches_reference, "round {round} column report differs");
            assert!(matches!(observed.route, DomainColumnRoute::Used { .. }));
            candidate_samples[round] = observed.elapsed;

            let observed = observe_backend(&scenario, &mutants, &fixed, limits, backend, workers);
            let matches_reference = exact_report_match(
                &reference_cold.report,
                &expected,
                &observed.report,
                &observed.encoded,
            );
            emit_column_pair_row(
                rows,
                baseline_arm,
                Some(round),
                observed.elapsed,
                setup,
                &observed.report,
                &observed.encoded,
                None,
                None,
                matches_reference,
            );
            assert!(matches_reference, "round {round} baseline report differs");
            reference_samples[round] = observed.elapsed;
        }
    }
    eprintln!(
        "column_pair_summary rows={rows} baseline_arm={baseline_arm} workers={workers} pairs={PAIRS} source_setup={setup:?} baseline_cold={:?} candidate_cold={:?} baseline_warm={reference_samples:?} candidate_warm={candidate_samples:?} outcome_parity=exact performance_status=not_qualified",
        reference_cold.elapsed, candidate_cold.elapsed,
    );
}

fn run_gpu<'p>(
    scenario: &'p Scenario,
    mutants: &'p [Mutant<'p>],
    fixed: &'p [FixedCase],
    limits: CampaignLimits,
    provider: &mut CudaMutationWindows,
) -> CampaignReport<'p> {
    let bounds = filament_exact::Bounds::new(
        fsl_foundation::setting::default_value_limits(),
        filament_exact::Cancel::new(),
    );
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Retained,
        64 * 1024 * 1024,
    );
    run_bounded_with_windows(
        scenario.request(mutants, fixed),
        &Jit,
        provider,
        CampaignResources {
            bounds: &bounds,
            storage: &storage,
            limits,
            workers: 4,
        },
    )
    .expect("the checked GPU campaign admits")
}

fn observe_fresh_gpu<'p>(
    scenario: &'p Scenario,
    mutants: &'p [Mutant<'p>],
    fixed: &'p [FixedCase],
    limits: CampaignLimits,
    max_device_bytes: usize,
) -> TimedCampaign<'p> {
    let started = Instant::now();
    let mut provider = CudaMutationWindows::new(max_device_bytes);
    let report = run_gpu(scenario, mutants, fixed, limits, &mut provider);
    let encoded = emit(black_box(&report));
    black_box(&encoded);
    drop(provider);
    TimedCampaign {
        elapsed: started.elapsed(),
        report,
        encoded,
    }
}

fn observe_resident_gpu<'p>(
    scenario: &'p Scenario,
    mutants: &'p [Mutant<'p>],
    fixed: &'p [FixedCase],
    limits: CampaignLimits,
    provider: &mut CudaMutationWindows,
) -> TimedCampaign<'p> {
    let started = Instant::now();
    let report = run_gpu(scenario, mutants, fixed, limits, provider);
    let encoded = emit(black_box(&report));
    black_box(&encoded);
    TimedCampaign {
        elapsed: started.elapsed(),
        report,
        encoded,
    }
}

fn assert_semantic_parity(reference: &CampaignReport<'_>, candidate: &CampaignReport<'_>) {
    assert_eq!(candidate.original, reference.original);
    assert_eq!(candidate.domain, reference.domain);
    assert_eq!(candidate.original_rows, reference.original_rows);
    assert_eq!(candidate.original_stop, reference.original_stop);
    assert_eq!(candidate.mutants, reference.mutants);
    assert_eq!(candidate.distinguishable, reference.distinguishable);
    assert_eq!(candidate.detected, reference.detected);
    assert_eq!(candidate.sensitivity, reference.sensitivity);
}

fn assert_campaign_work(reference: &CampaignReport<'_>, candidate: &CampaignReport<'_>) {
    assert_eq!(candidate.work.possible, reference.work.possible);
    assert_eq!(candidate.work.admitted, reference.work.admitted);
    assert_eq!(candidate.work.attempted, reference.work.attempted);
    assert_eq!(candidate.work.executed, reference.work.executed);
    assert_eq!(candidate.work.committed, reference.work.committed);
    assert_eq!(candidate.work.native_calls, reference.work.native_calls);
}

#[test]
#[ignore = "paired end-to-end CUDA campaign overhead on a qualified RTX host"]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn paired_checked_campaign_cuda_overhead_measurement() {
    for rows in [64, 1_024, 4_096] {
        measure_cuda_overhead(rows);
    }
}

fn measure_cuda_overhead(rows: usize) {
    let setup_started = Instant::now();
    let midpoint = rows / 2;
    let last = rows - 1;
    let domain = Domain {
        first: 0,
        last: i64::try_from(last).expect("measured domain fits an integer"),
    };
    let original = format!("x <= {midpoint}");
    let late = format!("x <= {midpoint} or x = {last}");
    let equal = format!("x < {}", midpoint + 1);
    let scenario = Scenario::with_domain(domain, &original, &["x <= 1", &late, &equal, &equal]);
    let mutants = scenario.variants();
    let fixed = [
        FixedCase {
            ordinal: 0,
            expected: true,
        },
        FixedCase {
            ordinal: midpoint,
            expected: true,
        },
        FixedCase {
            ordinal: last - 1,
            expected: false,
        },
    ];
    let limits = CampaignLimits {
        rows,
        proposals: 4 * rows + midpoint,
        native_calls: 5 * rows + 16,
        window_rows: 64,
        ..limits()
    };
    let expected_cuda_rows = 3 * rows + midpoint;
    let setup = setup_started.elapsed();
    let max_device_bytes = 2 * 64 * std::mem::size_of::<u32>();
    let mut resident_provider = CudaMutationWindows::new(max_device_bytes);
    let mut first = [Duration::ZERO; GPU_PATHS.len()];
    let mut warm = [[Duration::ZERO; PAIRS]; GPU_PATHS.len()];
    let mut expected_semantics = None;
    let mut result_bytes = [0; GPU_PATHS.len()];
    let mut reference_work = None;

    for round in 0..=PAIRS {
        let mut observations: [Option<TimedCampaign<'_>>; GPU_PATHS.len()] =
            std::array::from_fn(|_| None);
        for offset in 0..GPU_PATHS.len() {
            let path = (round + offset) % GPU_PATHS.len();
            observations[path] = Some(match path {
                0 => observe_cpu(&scenario, &mutants, &fixed, limits, true),
                1 => observe_cpu(&scenario, &mutants, &fixed, limits, false),
                2 => observe_fresh_gpu(&scenario, &mutants, &fixed, limits, max_device_bytes),
                3 => observe_resident_gpu(
                    &scenario,
                    &mutants,
                    &fixed,
                    limits,
                    &mut resident_provider,
                ),
                _ => unreachable!("all configured paths are covered"),
            });
        }

        let native = observations[1].as_ref().expect("the CPU reference ran");
        let semantics = format!(
            "{:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}",
            native.report.original,
            native.report.domain,
            native.report.original_rows,
            native.report.original_stop,
            native.report.mutants,
            native.report.distinguishable,
            native.report.detected,
            native.report.sensitivity,
        );
        if let Some(expected) = &expected_semantics {
            assert_eq!(&semantics, expected, "round {round} changed native report");
        } else {
            expected_semantics = Some(semantics);
            reference_work = Some((
                native.report.work.possible,
                native.report.work.admitted,
                native.report.work.native_calls,
                native.report.work.committed,
                native.report.work.preparations,
            ));
            assert_eq!(native.report.mutants[0].disposition, Disposition::Stronger);
            assert_eq!(native.report.mutants[1].disposition, Disposition::Weaker);
            assert_eq!(
                native.report.mutants[2].disposition,
                Disposition::Equivalent
            );
            assert_eq!(
                native.report.mutants[3].disposition,
                Disposition::Unresolved
            );
            assert_eq!(native.report.sensitivity, Some((1, 2)));
        }

        for (path, observed) in observations.iter().enumerate() {
            let observed = observed.as_ref().expect("each configured path ran");
            assert_semantic_parity(&native.report, &observed.report);
            assert_campaign_work(&native.report, &observed.report);
            if round > 0 {
                assert_eq!(observed.encoded.len(), result_bytes[path]);
            }
            if path < 2 {
                assert_eq!(observed.report.work.preparations, 5);
                assert_eq!(observed.report.work.provider_preparations, 0);
            } else {
                assert_eq!(observed.report.work.preparations, 1);
                assert_eq!(observed.report.work.provider_preparations, 5);
                assert_eq!(observed.report.work.submitted, expected_cuda_rows);
                assert_eq!(observed.report.work.accelerated, expected_cuda_rows);
                assert_eq!(observed.report.work.submission_unknown, 0);
                assert_eq!(observed.report.work.execution_unknown, 0);
            }
            if round == 0 {
                first[path] = observed.elapsed;
                result_bytes[path] = observed.encoded.len();
            } else {
                warm[path][round - 1] = observed.elapsed;
            }
        }
    }

    let (possible, admitted, native_calls, committed, cpu_preparations) =
        reference_work.expect("the native reference ran");
    eprintln!(
        "gpu_campaign rows={rows} window_rows=64 setup={setup:?} possible={possible} admitted={admitted} native_calls={native_calls} committed={committed} cpu_preparations={cpu_preparations} provider_result_bytes={:?} provider_attempts=5 cuda_rows={expected_cuda_rows} cuda_quota=4*rows+midpoint fallback_rows=rows fresh_provider=per_campaign resident_provider=shared_context_modules_reloaded=true",
        [result_bytes[2], result_bytes[3]],
    );
    for (path, samples) in warm.iter().enumerate() {
        let mut sorted = *samples;
        sorted.sort_unstable();
        eprintln!(
            "{} first={:?} median={:?} warm_pairs={samples:?}",
            GPU_PATHS[path],
            first[path],
            sorted[PAIRS / 2],
        );
    }
}
