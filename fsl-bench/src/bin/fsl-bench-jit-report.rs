// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record preparation metadata and summarize live Criterion JIT measurements.

use fsl_bench::kernel::{KernelCase, KernelKind, SIZES};
use fsl_eval::execution::PreparedEntries;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::string_edge;
use std::error::Error;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

const MARKER: &str = "evaluator-jit-run.json";
const GROUP: &str = "evaluator/jit";

#[string_edge]
fn main() -> Result<(), Box<dyn Error>> {
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("target"));
    let command = std::env::args()
        .nth(1)
        .ok_or_else(|| io::Error::other("expected start or report"))?;
    match command.as_str() {
        "start" => start(&target),
        "report" => report(&target),
        _ => Err(io::Error::other(format!("unknown command: {command}")).into()),
    }
}

fn start(target: &Path) -> Result<(), Box<dyn Error>> {
    fs::create_dir_all(target)?;
    let mut rows = Vec::new();
    for kind in KernelKind::ALL {
        for size in SIZES {
            let case = KernelCase::new(kind, size);
            if !case.matches_rust_reference(&case.call(&ObjectEnvironment::default())) {
                return Err(io::Error::other(format!(
                    "interpreter result differs from Rust reference: {} size {size}",
                    kind.name()
                ))
                .into());
            }
            let prepared = case
                .prepare_jit()
                .map_err(|failure| io::Error::other(format!("JIT prepare failed: {failure:?}")))?;
            let supported = prepared.unsupported().is_empty();
            if supported {
                let objects = ObjectEnvironment::default();
                if !case.matches_rust_reference(&case.call_jit(&prepared, &objects)) {
                    return Err(io::Error::other(format!(
                        "JIT result differs from Rust reference: {} size {size}",
                        kind.name()
                    ))
                    .into());
                }
            }
            rows.push(serde_json::json!({
                "kernel": kind.name(),
                "size": size,
                "supported": supported,
                "compile_work_units": prepared.compile_work_units(),
                "code_bytes": prepared.code_bytes(),
            }));
        }
    }
    let started = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    fs::write(
        target.join(MARKER),
        serde_json::to_vec_pretty(&serde_json::json!({
            "started_at_unix_nanos": started,
            "rows": rows,
        }))?,
    )?;
    println!("{GROUP}: correctness checked; measurement marker written");
    Ok(())
}

fn report(target: &Path) -> Result<(), Box<dyn Error>> {
    let marker: serde_json::Value = serde_json::from_slice(&fs::read(target.join(MARKER))?)?;
    let started = marker["started_at_unix_nanos"]
        .as_u64()
        .map(u128::from)
        .ok_or_else(|| io::Error::other("run marker is missing its timestamp"))?;
    let criterion = target.join("criterion").join(GROUP.replace('/', "_"));
    println!("{GROUP}: fresh Criterion estimates (ns per top-level call)");
    println!("kernel size code_bytes prepare_ns interpreter_ns jit_ns rust_ns break_even_calls");
    for metadata in marker["rows"].as_array().into_iter().flatten() {
        let kernel = metadata["kernel"]
            .as_str()
            .ok_or_else(|| io::Error::other("run marker row has no kernel"))?;
        let size = metadata["size"]
            .as_u64()
            .ok_or_else(|| io::Error::other("run marker row has no size"))?
            as usize;
        let code_bytes = metadata["code_bytes"]
            .as_u64()
            .ok_or_else(|| io::Error::other("run marker row has no code byte count"))?;
        let interpreter = estimate(&criterion, "interpreter", kernel, size, started)?;
        let rust = estimate(&criterion, "rust", kernel, size, started)?;
        if metadata["supported"] != true {
            println!(
                "{}",
                unsupported_row(kernel, size, code_bytes, interpreter, rust)
            );
            continue;
        }
        let Some(prepare) = estimate(&criterion, "jit-prepare", kernel, size, started)? else {
            continue;
        };
        let Some(interpreter) = interpreter else {
            continue;
        };
        let Some(jit) = estimate(&criterion, "jit-run", kernel, size, started)? else {
            continue;
        };
        let Some(rust) = rust else {
            continue;
        };
        let break_even = if jit < interpreter {
            Some((prepare / (interpreter - jit)).ceil() as u64)
        } else {
            None
        };
        println!(
            "{kernel} {size} {code_bytes} {:.2} {:.2} {:.2} {:.2} {}",
            prepare,
            interpreter,
            jit,
            rust,
            break_even.map_or_else(|| "never".to_owned(), |count| count.to_string()),
        );
    }
    Ok(())
}

fn format_estimate(estimate: Option<f64>) -> String {
    estimate.map_or_else(|| "unavailable".to_owned(), |value| format!("{value:.2}"))
}

fn unsupported_row(
    kernel: &str,
    size: usize,
    code_bytes: u64,
    interpreter: Option<f64>,
    rust: Option<f64>,
) -> String {
    format!(
        "{kernel} {size} {code_bytes} unsupported {} unsupported {} never",
        format_estimate(interpreter),
        format_estimate(rust),
    )
}

fn estimate(
    criterion: &Path,
    backend: &str,
    kernel: &str,
    size: usize,
    started: u128,
) -> Result<Option<f64>, Box<dyn Error>> {
    let path = criterion
        .join(format!("{backend}_{kernel}"))
        .join(size.to_string())
        .join("new/estimates.json");
    let Ok(metadata) = fs::metadata(&path) else {
        return Ok(None);
    };
    let modified = metadata.modified()?.duration_since(UNIX_EPOCH)?.as_nanos();
    if modified <= started {
        return Ok(None);
    }
    let estimates: serde_json::Value = serde_json::from_slice(&fs::read(path)?)?;
    estimates["mean"]["point_estimate"]
        .as_f64()
        .map(Some)
        .ok_or_else(|| io::Error::other("Criterion estimate has no mean point estimate").into())
}

#[cfg(test)]
mod tests {
    use super::unsupported_row;

    #[test]
    fn unsupported_jit_row_keeps_interpreter_and_rust_estimates() {
        assert_eq!(
            unsupported_row("fold", 5, 0, Some(12.5), Some(2.0)),
            "fold 5 0 unsupported 12.50 unsupported 2.00 never",
        );
    }
}
