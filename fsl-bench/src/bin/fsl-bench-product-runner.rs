// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare a live complete request through two public Driver executables.

use fsl_bench::product_runner::{compare_product_requests, ProductCommand};
use std::path::PathBuf;
use std::time::Duration;

fn usage() -> ! {
    eprintln!(
        "usage: fsl-bench-product-runner <row-id> <baseline-fsl> <baseline-backend> <candidate-fsl> <candidate-backend> <native-analyze-request.json> <pairs>=5+ <timeout-ms> <expected-exit-code>"
    );
    std::process::exit(2);
}

fn main() {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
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
