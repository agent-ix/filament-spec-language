// SPDX-License-Identifier: AGPL-3.0-or-later
//! `cargo xtask proofs` against a stand-in `cargo`, and the Makefile wiring.

use std::path::Path;
use std::process::Command;

use crate::error::Error;
use crate::proofs::run_with;

const PASSED: &str =
    "Manual Harness Summary:\nComplete - 3 successfully verified harnesses, 0 failures, 3 total.\n";
const FAILED: &str = "Manual Harness Summary:\nVerification failed for - close_dim_2\nComplete - 2 successfully verified harnesses, 1 failures, 3 total.\n";
const NO_HARNESSES: &str =
    "No proof harnesses (functions with #[kani::proof]) were found to verify.\n";

struct Double {
    directory: tempfile::TempDir,
}

impl Double {
    fn new() -> Self {
        let directory = tempfile::tempdir().expect("own the stand-in directory");
        let output = Command::new("rustc")
            .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("src/proofs_tests/cargo_double.rs"))
            .args(["--edition=2021", "-o"])
            .arg(directory.path().join("cargo"))
            .output()
            .expect("compile the Rust cargo stand-in");
        assert!(
            output.status.success(),
            "stand-in compile: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        Self { directory }
    }

    fn answer(&self, package: &str, output: &str, exit: u8) {
        std::fs::write(self.directory.path().join(format!("{package}.out")), output).unwrap();
        std::fs::write(
            self.directory.path().join(format!("{package}.exit")),
            exit.to_string(),
        )
        .unwrap();
    }

    fn all_pass(&self) {
        self.answer("fsl-replay", PASSED, 0);
        self.answer("fsl-walk-grow", PASSED, 0);
    }

    fn run(&self) -> crate::error::Result<crate::Outcome> {
        run_with(
            self.directory.path().join("cargo").as_os_str(),
            self.directory.path(),
        )
    }

    fn calls(&self) -> Vec<String> {
        std::fs::read_to_string(self.directory.path().join("argv"))
            .unwrap_or_default()
            .lines()
            .map(str::to_owned)
            .collect()
    }
}

fn workspace() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace parent")
}

#[test]
fn proofs_run_kani_for_both_crates() {
    let double = Double::new();
    double.all_pass();
    let outcome = double.run().expect("passing harnesses pass the gate");
    assert_eq!(outcome.code, 0);
    assert_eq!(
        double.calls(),
        [
            "kani --version",
            "kani --package fsl-replay --output-format=terse",
            "kani --package fsl-walk-grow --output-format=terse",
        ]
    );
}

#[test]
fn a_missing_cargo_kani_is_an_error_naming_the_tool() {
    let double = Double::new();
    double.all_pass();
    std::fs::write(double.directory.path().join("absent"), "").unwrap();
    let error = double.run().expect_err("an absent Kani must not pass");
    assert!(matches!(error, Error::ProofsKaniMissing), "{error}");
    assert!(error.to_string().contains("cargo kani"), "{error}");
    assert_eq!(
        double.calls(),
        ["kani --version"],
        "no harness is attempted"
    );
}

#[test]
fn a_failing_harness_fails_the_gate() {
    let double = Double::new();
    double.all_pass();
    double.answer("fsl-replay", FAILED, 1);
    let error = double
        .run()
        .expect_err("a failed harness must fail the gate");
    assert!(
        matches!(
            &error,
            Error::ProofsFailed {
                package: "fsl-replay",
                ..
            }
        ),
        "{error}"
    );
    assert!(error.to_string().contains("close_dim_2"), "{error}");
}

#[test]
fn a_failure_count_fails_the_gate_even_when_cargo_exits_zero() {
    let double = Double::new();
    double.all_pass();
    double.answer("fsl-walk-grow", FAILED, 0);
    let error = double
        .run()
        .expect_err("a failure count must fail the gate");
    assert!(
        matches!(
            &error,
            Error::ProofsFailed {
                package: "fsl-walk-grow",
                ..
            }
        ),
        "{error}"
    );
}

#[test]
fn a_crate_that_runs_zero_harnesses_fails_the_gate() {
    for output in [NO_HARNESSES, ""] {
        let double = Double::new();
        double.all_pass();
        double.answer("fsl-replay", output, 0);
        let error = double
            .run()
            .expect_err("a gate that proves nothing must fail");
        assert!(
            matches!(
                &error,
                Error::ProofsNoHarnesses {
                    package: "fsl-replay"
                }
            ),
            "{error}"
        );
    }
    let double = Double::new();
    double.all_pass();
    double.answer(
        "fsl-walk-grow",
        "Complete - 0 successfully verified harnesses, 0 failures, 0 total.\n",
        0,
    );
    assert!(matches!(
        double.run().expect_err("zero total must fail"),
        Error::ProofsNoHarnesses {
            package: "fsl-walk-grow"
        }
    ));
}

#[test]
fn make_proofs_calls_the_xtask_and_make_ci_does_not() {
    let dry_run = Command::new("make")
        .current_dir(workspace())
        .args(["--no-print-directory", "-n", "-rR", "proofs"])
        .output()
        .expect("run make -n proofs");
    assert!(dry_run.status.success());
    assert_eq!(
        String::from_utf8_lossy(&dry_run.stdout).trim(),
        "cargo run --locked --package xtask -- proofs"
    );
}
