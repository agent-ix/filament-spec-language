// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-563, FR-295: the JIT against the interpreter over generated units.

use filament_eval::ExecutionBackendChoice;
use filament_exact::Cancel;
use fsl_jit::Jit;
use fsl_qualification::{
    run_parity, run_parity_with_seeded_work_budgets, ParityInputs, ParityLimits,
};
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

#[trace(
    "FR-295-AC-1",
    "FR-295-AC-5",
    "FR-295-AC-6",
    "FR-560-AC-4",
    "FR-561-AC-3",
    "FR-568-AC-4",
    "TC-779",
    "TC-1400"
)]
#[test]
fn jit_matches_the_interpreter_over_the_default_seeded_ten_thousand_units() {
    fsl_jit::begin_relocation_run_for_test();
    let report = gate(10_000);
    let relocations = fsl_jit::finish_relocation_run_for_test();
    let backend = &report.backends[0];
    assert!(backend.compared > 0);
    assert!(
        backend.unsupported.is_empty(),
        "generated covered entries must prepare: {:?}",
        backend.unsupported.first()
    );
    assert_eq!(
        report.exit_code(),
        0,
        "{} findings, first: {:#?}",
        backend.total_findings,
        backend.findings.first()
    );
    assert!(relocations.blocks > 0);
    assert!(relocations.kernel_shim_targets > 0);
    assert!(relocations.entry_signatures > 0);
    assert_eq!(relocations.bad_entry_signatures, 0);
    assert!(
        relocations.findings.is_empty(),
        "unexpected relocation targets: {:?}",
        relocations.findings.first()
    );
}

#[trace("FR-295-AC-2", "TC-780")]
#[test]
fn seeded_work_budget_draws_keep_jit_outcomes_and_charge_points_in_parity() {
    let corpus = tempfile::tempdir().expect("a parity corpus directory");
    std::fs::write(corpus.path().join("complete-v1.json"), "{\"vectors\":[]}")
        .expect("an empty fixture corpus");
    let mut inputs = ParityInputs::new(corpus.path());
    inputs.count = 1_000;
    let report = run_parity_with_seeded_work_budgets(
        &[(ExecutionBackendChoice::Jit, &Jit, Some(fsl_jit::coverage()))],
        &inputs,
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .expect("the seeded budget run completes");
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
