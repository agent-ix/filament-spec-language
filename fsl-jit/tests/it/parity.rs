// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-563, FR-295: the JIT against the interpreter over generated units.

use filament_eval::ExecutionBackendChoice;
use filament_exact::Cancel;
use fsl_jit::Jit;
use fsl_qualification::{run_parity, ParityInputs, ParityLimits};
use ix_trace_rs::trace;

/// Smoke test, deliberately untagged (TC-1386 verifies the runner itself, in
/// `fsl-conformance`): the first 200 admitted units at the default seed show no
/// finding. It stops before unit 555, so it is not the gate.
#[test]
fn parity_smoke_over_the_first_200_generated_units() {
    let report = gate(200);
    let backend = &report.backends[0];
    assert!(backend.compared > 0);
    assert_eq!(
        report.exit_code(),
        0,
        "{} findings, first: {:#?}",
        backend.total_findings,
        backend.findings.first()
    );
}

/// The generated program exercises exact integers larger than the machine
/// register width through nested calls and arithmetic.
#[test]
fn the_jit_passes_the_parity_gate_over_300_generated_units() {
    let report = gate(300);
    assert_eq!(
        report.exit_code(),
        0,
        "{:#?}",
        report.backends[0].findings.first()
    );
}

#[trace("FR-295-AC-1")]
#[test]
fn profiled_parity_matches_the_ordinary_verdict_and_reports_jit_metrics() {
    let ordinary = gate(1);
    let (profiled, profile) = profiled_gate(1);

    assert_eq!(profiled.units, ordinary.units);
    assert_eq!(profiled.discarded, ordinary.discarded);
    assert_eq!(profiled.exit_code(), ordinary.exit_code());
    assert_eq!(profiled.exit_code(), 0);
    assert_eq!(profile.backends.len(), 1);
    assert_eq!(profile.backends[0].backend, ExecutionBackendChoice::Jit);
    assert!(profile.backends[0].prepare_nanos > 0);
    assert!(profile.backends[0].run_nanos > 0);
    assert!(
        profile.backends[0].compile_work_units.is_some(),
        "profile counters unavailable; parity findings: {:#?}",
        profiled.backends[0].findings
    );
    assert!(
        profile.backends[0].code_bytes.is_some(),
        "code-byte counter unavailable; parity findings: {}",
        profiled.backends[0].total_findings
    );
    assert!(profile.reference_prepare_nanos > 0);
    assert!(profile.reference_run_nanos > 0);
}

fn gate(count: u64) -> fsl_qualification::ParityReport {
    let corpus = tempfile::tempdir().expect("a parity corpus directory");
    std::fs::write(corpus.path().join("complete-v1.json"), "{\"vectors\":[]}")
        .expect("an empty fixture corpus");
    run_parity(
        &[(ExecutionBackendChoice::Jit, &Jit, Some(fsl_jit::coverage()))],
        &ParityInputs {
            corpus: corpus.path().to_path_buf(),
            count,
            seed: fsl_qualification::DEFAULT_PARITY_SEED,
            clauses: Vec::new(),
        },
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .expect("the gate runs")
}

fn profiled_gate(
    count: u64,
) -> (
    fsl_qualification::ParityReport,
    fsl_qualification::ParityProfile,
) {
    let corpus = tempfile::tempdir().expect("a parity corpus directory");
    std::fs::write(corpus.path().join("complete-v1.json"), "{\"vectors\":[]}")
        .expect("an empty fixture corpus");
    fsl_qualification::run_parity_profiled(
        &[(ExecutionBackendChoice::Jit, &Jit, Some(fsl_jit::coverage()))],
        &ParityInputs {
            corpus: corpus.path().to_path_buf(),
            count,
            seed: fsl_qualification::DEFAULT_PARITY_SEED,
            clauses: Vec::new(),
        },
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .expect("profiled parity run completes")
}
