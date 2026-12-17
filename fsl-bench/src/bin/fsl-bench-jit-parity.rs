// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run the FR-295 generated-unit population and print its CG-2 timings.

use filament_eval::ExecutionBackendChoice;
use filament_exact::Cancel;
use fsl_jit::Jit;
use fsl_qualification::{run_parity_profiled, BackendEntry, ParityInputs, ParityLimits};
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
    let backends: [BackendEntry<'_>; 1] =
        [(ExecutionBackendChoice::Jit, &Jit, Some(fsl_jit::coverage()))];
    let (report, profile) =
        run_parity_profiled(&backends, &inputs, &ParityLimits::default(), &Cancel::new())?;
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
        let total_jit = jit.prepare_nanos.saturating_add(jit.run_nanos);
        let verdict = if std::env::consts::ARCH == "x86_64"
            && std::env::consts::OS == "linux"
            && total_jit < profile.reference_run_nanos
        {
            "CG-3 condition 3 passes on x86_64 Linux"
        } else if std::env::consts::ARCH == "x86_64" && std::env::consts::OS == "linux" {
            "CG-3 condition 3 reopens on x86_64 Linux"
        } else {
            "CG-3 condition 3 not evaluated on this host"
        };
        println!(
            "{verdict}: JIT prepare+run_ms={:.3}, interpreter run_ms={:.3}",
            total_jit as f64 / 1_000_000.0,
            profile.reference_run_nanos as f64 / 1_000_000.0,
        );
    }
    println!("component_profile=unavailable (the current call boundary does not separate generated code, shims, metering and entry overhead)");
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
