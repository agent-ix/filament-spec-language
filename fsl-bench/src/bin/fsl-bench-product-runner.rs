// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare live complete requests and qualify release scorecards.

use fsl_bench::product_runner::early::run_early_request;
use fsl_bench::product_runner::scorecard::evaluate_release_scorecard;
use fsl_bench::product_runner::{
    compare_product_requests, observe_product_request, run_tlc_reference, ProductCommand,
    ProductExecutionClass, TlcCommand,
};
use ix_trace_rs::implements;
use std::io::{self, Write};
use std::path::PathBuf;
use std::time::Duration;

#[path = "fsl-bench-product-runner/early_fixtures.rs"]
mod early_fixtures;
#[path = "fsl-bench-product-runner/safety_fixtures.rs"]
mod safety_fixtures;

fn usage() -> ! {
    eprintln!(
        "usage: fsl-bench-product-runner <row-id> <baseline-fsl> <baseline-backend> <candidate-fsl> <candidate-backend> <native-analyze-request.json> <pairs>=5+ <timeout-ms> <expected-exit-code> [baseline-class candidate-class]\n       fsl-bench-product-runner observe <row-id> <fsl> <expected-backend> <request.json> <timeout-ms> <expected-exit-code> [expected-class]\n       fsl-bench-product-runner tlc <row-id> <executable> <arguments.json> <timeout-ms> <expected-exit-code>\nexpected-class: any | general | compiled | mixed"
    );
    eprintln!("       fsl-bench-product-runner gate <scorecard.json>");
    eprintln!("       fsl-bench-product-runner early <request-manifest.json>");
    eprintln!("       fsl-bench-product-runner early-fixtures <new-directory>");
    eprintln!("       fsl-bench-product-runner safety-fixtures <new-directory>");
    std::process::exit(2);
}

fn main() {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    if arguments
        .first()
        .is_some_and(|argument| argument == "observe")
    {
        run_observation(&arguments[1..]);
    }
    if arguments.first().is_some_and(|argument| argument == "tlc") {
        run_tlc(&arguments[1..]);
    }
    if arguments.first().is_some_and(|argument| argument == "gate") {
        run_scorecard(&arguments[1..]);
    }
    if arguments
        .first()
        .is_some_and(|argument| argument == "early")
    {
        run_early(&arguments[1..]);
    }
    if arguments
        .first()
        .is_some_and(|argument| argument == "early-fixtures")
    {
        let [_, directory] = arguments.as_slice() else {
            usage()
        };
        if let Err(error) = early_fixtures::write(&PathBuf::from(directory)) {
            eprintln!("product runner could not write the early fixtures: {error}");
            std::process::exit(2);
        }
        return;
    }
    if arguments
        .first()
        .is_some_and(|argument| argument == "safety-fixtures")
    {
        let [_, directory] = arguments.as_slice() else {
            usage()
        };
        if let Err(error) = safety_fixtures::write(&PathBuf::from(directory)) {
            eprintln!("product runner could not write the safety fixtures: {error}");
            std::process::exit(2);
        }
        return;
    }
    if !matches!(arguments.len(), 9 | 11) {
        usage();
    }
    let text = |index: usize| arguments[index].to_str().unwrap_or_else(|| usage());
    let pairs = text(6).parse::<usize>().unwrap_or_else(|_| usage());
    let timeout_ms = text(7).parse::<u64>().unwrap_or_else(|_| usage());
    let expected_exit_code = text(8).parse::<i32>().unwrap_or_else(|_| usage());
    let baseline_class = (arguments.len() == 11)
        .then(|| expected_class(text(9)).unwrap_or_else(|| usage()))
        .flatten();
    let candidate_class = (arguments.len() == 11)
        .then(|| expected_class(text(10)).unwrap_or_else(|| usage()))
        .flatten();
    let baseline = ProductCommand {
        executable: PathBuf::from(&arguments[1]),
        expected_backend: text(2).to_owned(),
        expected_execution_class: baseline_class,
        expected_exit_code,
    };
    let candidate = ProductCommand {
        executable: PathBuf::from(&arguments[3]),
        expected_backend: text(4).to_owned(),
        expected_execution_class: candidate_class,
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
    finish(&report, report.qualified);
}

#[implements("NFR-141-AC-33")]
fn run_scorecard(arguments: &[std::ffi::OsString]) -> ! {
    let [path] = arguments else {
        usage();
    };
    let report = evaluate_release_scorecard(&PathBuf::from(path)).unwrap_or_else(|error| {
        eprintln!("product runner could not read the release scorecard: {error}");
        std::process::exit(2);
    });
    finish(&report, report.qualified);
}

#[implements("NFR-141-AC-35")]
fn run_early(arguments: &[std::ffi::OsString]) -> ! {
    let [path] = arguments else {
        usage();
    };
    let report = std::fs::File::open(path)
        .and_then(|file| serde_json::from_reader(file).map_err(io::Error::from))
        .and_then(run_early_request)
        .unwrap_or_else(|error| {
            eprintln!("product runner could not collect the early request: {error}");
            std::process::exit(2);
        });
    finish(&report, report.qualified);
}

fn finish(report: &impl serde::Serialize, qualified: bool) -> ! {
    let mut stdout = io::stdout().lock();
    if let Err(error) = serde_json::to_writer(&mut stdout, report)
        .and_then(|()| stdout.write_all(b"\n").map_err(serde_json::Error::io))
        .and_then(|()| stdout.flush().map_err(serde_json::Error::io))
    {
        eprintln!("product runner could not write its report: {error}");
        std::process::exit(2);
    }
    std::process::exit(if qualified { 0 } else { 1 });
}

fn run_observation(arguments: &[std::ffi::OsString]) -> ! {
    if !matches!(arguments.len(), 6 | 7) {
        usage();
    }
    let text = |index: usize| arguments[index].to_str().unwrap_or_else(|| usage());
    let timeout_ms = text(4).parse::<u64>().unwrap_or_else(|_| usage());
    let expected_exit_code = text(5).parse::<i32>().unwrap_or_else(|_| usage());
    let expected_execution_class = (arguments.len() == 7)
        .then(|| expected_class(text(6)).unwrap_or_else(|| usage()))
        .flatten();
    let product = ProductCommand {
        executable: PathBuf::from(&arguments[1]),
        expected_backend: text(2).to_owned(),
        expected_execution_class,
        expected_exit_code,
    };
    let observation = match observe_product_request(
        text(0),
        &product,
        &PathBuf::from(&arguments[3]),
        Duration::from_millis(timeout_ms),
    ) {
        Ok(observation) => observation,
        Err(error) => {
            eprintln!("product runner could not observe the request: {error}");
            std::process::exit(2);
        }
    };
    let complete = observation.route_qualified
        && observation.settled_result
        && observation.expected_exit
        && observation.outcome_present;
    finish(&observation, complete);
}

fn expected_class(value: &str) -> Option<Option<ProductExecutionClass>> {
    match value {
        "any" => Some(None),
        "general" => Some(Some(ProductExecutionClass::General)),
        "compiled" => Some(Some(ProductExecutionClass::Compiled)),
        "mixed" => Some(Some(ProductExecutionClass::Mixed)),
        _ => None,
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
    finish(&report, report.refusal.is_none());
}
