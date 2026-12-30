// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare a live complete request through two public Driver executables.

use fsl_bench::product_runner::{
    compare_product_requests, observe_product_request, run_tlc_reference, ProductCommand,
    ProductExecutionClass, TlcCommand,
};
use fsl_bench::qsl5114::write_hanoi_bundle;
use std::path::PathBuf;
use std::time::Duration;

fn usage() -> ! {
    eprintln!(
        "usage: fsl-bench-product-runner <row-id> <baseline-fsl> <baseline-backend> <candidate-fsl> <candidate-backend> <native-analyze-request.json> <pairs>=5+ <timeout-ms> <expected-exit-code> [baseline-class candidate-class]\n       fsl-bench-product-runner observe <row-id> <fsl> <expected-backend> <request.json> <timeout-ms> <expected-exit-code> [expected-class]\n       fsl-bench-product-runner tlc <row-id> <executable> <arguments.json> <timeout-ms> <expected-exit-code>\n       fsl-bench-product-runner hanoi-bundle <output-directory> <disks>\nexpected-class: any | general | compiled | mixed"
    );
    std::process::exit(2);
}

fn main() {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    if arguments
        .first()
        .is_some_and(|argument| argument == "hanoi-bundle")
    {
        run_hanoi_bundle(&arguments[1..]);
    }
    if arguments
        .first()
        .is_some_and(|argument| argument == "observe")
    {
        run_observation(&arguments[1..]);
    }
    if arguments.first().is_some_and(|argument| argument == "tlc") {
        run_tlc(&arguments[1..]);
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
    if let Err(error) = serde_json::to_writer(std::io::stdout().lock(), &report) {
        eprintln!("product runner could not encode its report: {error}");
        std::process::exit(2);
    }
    println!();
    if !report.qualified {
        std::process::exit(1);
    }
}

fn run_hanoi_bundle(arguments: &[std::ffi::OsString]) -> ! {
    if arguments.len() != 2 {
        usage();
    }
    let directory = PathBuf::from(&arguments[0]);
    let disks = arguments[1]
        .to_str()
        .and_then(|value| value.parse::<usize>().ok())
        .unwrap_or_else(|| usage());
    let bundle = match write_hanoi_bundle(&directory, disks) {
        Ok(bundle) => bundle,
        Err(error) => {
            eprintln!("product runner could not write Hanoi request: {error}");
            std::process::exit(2);
        }
    };
    let report = serde_json::json!({
        "domain_identity":bundle.domain_identity,
        "module_name":bundle.module_name,
        "disks":disks,
        "expected_distinct_states":3u128.pow(u32::try_from(disks).unwrap_or(u32::MAX)),
        "directory":directory,
        "files":["model.native","program.native","initial.json","request.json"]
    });
    if let Err(error) = serde_json::to_writer(std::io::stdout().lock(), &report) {
        eprintln!("product runner could not encode Hanoi request summary: {error}");
        std::process::exit(2);
    }
    println!();
    std::process::exit(0);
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
    if let Err(error) = serde_json::to_writer(std::io::stdout().lock(), &observation) {
        eprintln!("product runner could not encode the observation: {error}");
        std::process::exit(2);
    }
    println!();
    std::process::exit(if complete { 0 } else { 1 });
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
