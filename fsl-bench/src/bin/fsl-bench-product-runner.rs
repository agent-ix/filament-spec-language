// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare a live complete request through two public Driver executables.

use fsl_bench::product_runner::{
    compare_product_requests, run_tlc_reference, ProductCommand, TlcCommand,
};
use std::path::PathBuf;
use std::time::Duration;

fn usage() -> ! {
    eprintln!(
        "usage: fsl-bench-product-runner <row-id> <baseline-fsl> <baseline-backend> <candidate-fsl> <candidate-backend> <native-analyze-request.json> <pairs>=5+ <timeout-ms> <expected-exit-code>\n       fsl-bench-product-runner tlc <row-id> <executable> <arguments.json> <timeout-ms> <expected-exit-code>"
    );
    std::process::exit(2);
}

fn main() {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    if arguments.first().is_some_and(|argument| argument == "tlc") {
        run_tlc(&arguments[1..]);
    }
    if arguments.len() != 9 {
        usage();
    }
    let text = |index: usize| arguments[index].to_str().unwrap_or_else(|| usage());
    let pairs = text(6).parse::<usize>().unwrap_or_else(|_| usage());
    let timeout_ms = text(7).parse::<u64>().unwrap_or_else(|_| usage());
    let expected_exit_code = text(8).parse::<i32>().unwrap_or_else(|_| usage());
    let baseline = ProductCommand {
        executable: PathBuf::from(&arguments[1]),
        expected_backend: text(2).to_owned(),
        expected_exit_code,
    };
    let candidate = ProductCommand {
        executable: PathBuf::from(&arguments[3]),
        expected_backend: text(4).to_owned(),
        expected_exit_code,
    };
    let request = PathBuf::from(&arguments[5]);
    let report = match compare_product_requests(
        text(0),
        &baseline,
        &candidate,
        &request,
        pairs,
        Duration::from_millis(timeout_ms),
    ) {
        Ok(report) => report,
        Err(error) => {
            eprintln!("product runner could not collect the request: {error}");
            std::process::exit(2);
        }
    };
    if let Err(error) = serde_json::to_writer(std::io::stdout().lock(), &report) {
        eprintln!("product runner could not encode its report: {error}");
        std::process::exit(2);
    }
    println!();
    if !report.qualified {
        std::process::exit(1);
    }
}

fn run_tlc(arguments: &[std::ffi::OsString]) -> ! {
    if arguments.len() != 5 {
        usage();
    }
    let text = |index: usize| arguments[index].to_str().unwrap_or_else(|| usage());
    let timeout_ms = text(3).parse::<u64>().unwrap_or_else(|_| usage());
    let expected_exit_code = text(4).parse::<i32>().unwrap_or_else(|_| usage());
    let tlc_arguments: Vec<String> = std::fs::read(text(2))
        .ok()
        .and_then(|bytes| serde_json::from_slice(&bytes).ok())
        .unwrap_or_else(|| usage());
    let command = TlcCommand {
        executable: PathBuf::from(text(1)),
        arguments: tlc_arguments,
        expected_exit_code,
    };
    let report = match run_tlc_reference(text(0), &command, Duration::from_millis(timeout_ms)) {
        Ok(report) => report,
        Err(error) => {
            eprintln!("TLC runner could not collect the reference: {error}");
            std::process::exit(2);
        }
    };
    if let Err(error) = serde_json::to_writer(std::io::stdout().lock(), &report) {
        eprintln!("TLC runner could not encode its report: {error}");
        std::process::exit(2);
    }
    println!();
    if report.refusal.is_some() {
        std::process::exit(1);
    }
    std::process::exit(0);
}
