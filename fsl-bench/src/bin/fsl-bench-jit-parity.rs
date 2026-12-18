// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run the FR-295 generated-unit population and print its CG-2 timings.

use filament_eval::ExecutionBackendChoice;
use filament_exact::Cancel;
use fsl_jit::Jit;
use fsl_qualification::{
    run_parity_profiled, BackendEntry, ParityInputs, ParityLimits, ParityReport,
    DEFAULT_PARITY_SEED,
};
use std::error::Error;
use std::fs;

fn main() -> Result<(), Box<dyn Error>> {
    let count = std::env::args()
        .nth(1)
        .map_or(Ok(10_000), |value| value.parse::<u64>())?;
    if count == 0 {
        return Err("generated-unit count must be positive".into());
    }
    let corpus = tempfile::tempdir()?;
    fs::write(corpus.path().join("complete-v1.json"), r#"{"vectors":[]}"#)?;
    let mut inputs = ParityInputs::new(corpus.path());
    inputs.count = count;
    let backend: BackendEntry<'_> = (ExecutionBackendChoice::Jit, &Jit, Some(fsl_jit::coverage()));
    let (report, profile) =
        run_parity_profiled(backend, &inputs, &ParityLimits::default(), &Cancel::new())?;
    println!(
        "host={}-{} seed={} units={} discarded={} parity_exit={}",
        std::env::consts::ARCH,
        std::env::consts::OS,
        report.seed,
        report.units,
        report.discarded,
        report.exit_code(),
    );
    println!(
        "backend prepare_ms run_ms code_bytes compile_work_units compared findings unsupported"
    );
    for (backend, measured) in report.backends.iter().zip(profile.backends.iter()) {
        println!(
            "{:?} {:.3} {:.3} {} {} {} {} {}",
            backend.backend,
            measured.prepare_nanos as f64 / 1_000_000.0,
            measured.run_nanos as f64 / 1_000_000.0,
            measured
                .code_bytes
                .map_or_else(|| "unavailable".to_owned(), |n| n.to_string()),
            measured
                .compile_work_units
                .map_or_else(|| "unavailable".to_owned(), |n| n.to_string()),
            backend.compared,
            backend.total_findings,
            backend.unsupported.len(),
        );
    }
    println!(
        "Interpreter prepare_ms={:.3} run_ms={:.3}",
        profile.reference_prepare_nanos as f64 / 1_000_000.0,
        profile.reference_run_nanos as f64 / 1_000_000.0,
    );
    if let Some(jit) = profile.backends.first() {
        let compared = report
            .backends
            .first()
            .map_or(0, |backend| backend.compared);
        let (interpreter_ns_per_call, jit_ns_per_call, break_even_calls) = if compared == 0 {
            (None, None, None)
        } else {
            let interpreter_ns = profile.reference_run_nanos as f64 / compared as f64;
            let jit_ns = jit.run_nanos as f64 / compared as f64;
            let break_even = (interpreter_ns > jit_ns).then(|| {
                let additional_prepare_nanos = jit
                    .prepare_nanos
                    .saturating_sub(profile.reference_prepare_nanos);
                (additional_prepare_nanos as f64 / (interpreter_ns - jit_ns)).ceil() as u64
            });
            (Some(interpreter_ns), Some(jit_ns), break_even)
        };
        println!(
            "per_compared_call interpreter_ns={} jit_ns={} break_even_calls={}",
            interpreter_ns_per_call.map_or_else(|| "unavailable".to_owned(), |n| format!("{n:.3}")),
            jit_ns_per_call.map_or_else(|| "unavailable".to_owned(), |n| format!("{n:.3}")),
            break_even_calls.map_or_else(|| "never".to_owned(), |n| n.to_string()),
        );
        if cg3_measurement_eligible(count, &report) {
            let total_jit = jit.prepare_nanos.saturating_add(jit.run_nanos);
            if std::env::consts::ARCH == "x86_64" && std::env::consts::OS == "linux" {
                let verdict = if total_jit < profile.reference_run_nanos {
                    "CG-3 condition 3 passes on x86_64 Linux"
                } else {
                    "CG-3 condition 3 reopens on x86_64 Linux"
                };
                println!(
                    "{verdict}: JIT prepare+run_ms={:.3}, interpreter run_ms={:.3}",
                    total_jit as f64 / 1_000_000.0,
                    profile.reference_run_nanos as f64 / 1_000_000.0,
                );
            } else {
                println!("CG-3 status: not evaluated on this host");
            }
        } else {
            println!(
                "CG-3 status: not evaluated; requires a complete, clean 10,000-unit run with all JIT entries compared"
            );
        }
    }
    println!("component_profile=not_measured (Meter::charge has no opt-in timing hook, and charges run across prepared-entry, shim and evaluator-helper paths)");
    if report.units != inputs.count || report.exit_code() != 0 {
        return Err(format!(
            "CG-2 parity did not complete cleanly: units={} expected={} exit={}",
            report.units,
            inputs.count,
            report.exit_code()
        )
        .into());
    }
    Ok(())
}

fn cg3_measurement_eligible(requested_units: u64, report: &ParityReport) -> bool {
    let [backend] = report.backends.as_slice() else {
        return false;
    };
    requested_units == 10_000
        && report.seed == DEFAULT_PARITY_SEED
        && report.units == 10_000
        && report.exit_code() == 0
        && report.unbuildable.is_empty()
        && report.native_outcomes.iter().all(|outcome| outcome.matched)
        && backend.backend == ExecutionBackendChoice::Jit
        && backend.compared > 0
        && backend.total_findings == 0
        && backend.unsupported.is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_eval::{EnvironmentRefusal, UnsupportedCause, UnsupportedEntry};
    use fsl_qualification::{BackendReport, UnsupportedRecord};

    fn report(compared: u64, findings: u64, unsupported: bool) -> ParityReport {
        let unsupported = unsupported
            .then(|| UnsupportedRecord {
                unit: "0".to_owned(),
                entry: "kernel".to_owned(),
                reason: UnsupportedEntry {
                    backend: ExecutionBackendChoice::Jit,
                    cause: UnsupportedCause::EnvironmentRefused(
                        EnvironmentRefusal::ExecutableMemoryRefused,
                    ),
                },
            })
            .into_iter()
            .collect();
        ParityReport {
            seed: DEFAULT_PARITY_SEED,
            units: 10_000,
            not_selected: 0,
            discarded: 0,
            unbuildable: Vec::new(),
            native_outcomes: Vec::new(),
            backends: vec![BackendReport {
                backend: ExecutionBackendChoice::Jit,
                compared,
                unsupported,
                findings: Vec::new(),
                total_findings: findings,
            }],
        }
    }

    #[test]
    fn cg3_verdict_requires_full_clean_compared_population() {
        let clean = report(194_420, 0, false);
        assert!(cg3_measurement_eligible(10_000, &clean));
        assert!(!cg3_measurement_eligible(200, &clean));

        for incomplete in [
            report(194_420, 1, false),
            report(0, 0, false),
            report(194_420, 0, true),
        ] {
            assert!(!cg3_measurement_eligible(10_000, &incomplete));
        }
    }
}
