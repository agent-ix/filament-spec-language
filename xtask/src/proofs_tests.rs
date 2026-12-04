// SPDX-License-Identifier: AGPL-3.0-or-later
//! `cargo xtask proofs` against a stand-in `cargo` and a fixture workspace,
//! and the Makefile wiring.

use std::ffi::OsStr;
use std::path::Path;
use std::process::Command;

use crate::error::Error;
use crate::proofs::{proof_packages, run_with};

const PASSED: &str =
    "Manual Harness Summary:\nComplete - 3 successfully verified harnesses, 0 failures, 3 total.\n";
const FAILED: &str = "Manual Harness Summary:\nVerification failed for - close_dim_2\nComplete - 2 successfully verified harnesses, 1 failures, 3 total.\n";
const NO_HARNESSES: &str =
    "No proof harnesses (functions with #[kani::proof]) were found to verify.\n";
const HARNESS: &str = "#[kani::proof]\nfn proves_something() {}\n";

struct Double {
    directory: tempfile::TempDir,
    packages: Vec<(String, String, String)>,
}

impl Double {
    /// A fixture workspace with the crates `fsl-replay` and `fsl-walk-grow`,
    /// each holding a harness, and a `cargo` stand-in that reports them.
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
        let mut double = Self {
            directory,
            packages: Vec::new(),
        };
        double.crate_source("fsl-replay", "src/zone/proofs.rs", HARNESS);
        double.crate_source("fsl-walk-grow", "src/lib.rs", HARNESS);
        double
    }

    /// Add a workspace crate whose file `path` holds `source`.
    fn crate_source(&mut self, package: &str, path: &str, source: &str) {
        let root = self.directory.path().join("crates").join(package);
        let file = root.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, source).unwrap();
        let manifest = root.join("Cargo.toml");
        std::fs::write(&manifest, "[package]\n").unwrap();
        self.packages.push((
            package.to_owned(),
            manifest.display().to_string(),
            root.join("src/lib.rs").display().to_string(),
        ));
        self.answer(package, PASSED, 0);
    }

    fn answer(&self, package: &str, output: &str, exit: u8) {
        std::fs::write(self.directory.path().join(format!("{package}.out")), output).unwrap();
        std::fs::write(
            self.directory.path().join(format!("{package}.exit")),
            exit.to_string(),
        )
        .unwrap();
    }

    fn cargo(&self) -> std::path::PathBuf {
        self.directory.path().join("cargo")
    }

    fn metadata(&self) {
        let packages: Vec<_> = self
            .packages
            .iter()
            .map(|(name, manifest, source)| {
                serde_json::json!({
                    "name": name,
                    "manifest_path": manifest,
                    "targets": [
                        {"kind": ["lib"], "src_path": source},
                        {"kind": ["custom-build"], "src_path": manifest.replace("Cargo.toml", "build.rs")},
                    ],
                })
            })
            .collect();
        std::fs::write(
            self.directory.path().join("metadata.json"),
            serde_json::json!({ "packages": packages }).to_string(),
        )
        .unwrap();
    }

    fn run(&self) -> crate::error::Result<crate::Outcome> {
        self.metadata();
        run_with(self.cargo().as_os_str(), self.directory.path())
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

const METADATA_CALL: &str = "metadata --no-deps --format-version 1";

#[test]
fn proofs_run_kani_for_each_crate_that_holds_a_harness_and_skip_the_rest() {
    let mut double = Double::new();
    double.crate_source(
        "fsl-plain",
        "src/lib.rs",
        "//! Mentions #[kani::proof] in prose only.\nfn plain() {}\n",
    );
    let outcome = double.run().expect("passing harnesses pass the gate");
    assert_eq!(outcome.code, 0);
    assert_eq!(
        double.calls(),
        [
            "kani --version",
            METADATA_CALL,
            "kani --package fsl-replay --output-format=terse",
            "kani --package fsl-walk-grow --output-format=terse",
        ],
        "a crate without a harness line is not run"
    );
}

#[test]
fn a_new_crate_with_a_harness_is_run_without_any_list_edit() {
    let mut double = Double::new();
    double.crate_source("fsl-brand-new", "src/proofs/inner.rs", HARNESS);
    double.run().expect("passing harnesses pass the gate");
    assert!(
        double
            .calls()
            .contains(&"kani --package fsl-brand-new --output-format=terse".to_owned()),
        "{:?}",
        double.calls()
    );
}

#[test]
fn discovery_ignores_build_output_and_hidden_directories() {
    let mut double = Double::new();
    double.crate_source("fsl-built", "src/target/generated.rs", HARNESS);
    double.crate_source("fsl-hidden", "src/.cache/generated.rs", HARNESS);
    double.run().expect("passing harnesses pass the gate");
    let calls = double.calls().join("\n");
    assert!(!calls.contains("fsl-built") && !calls.contains("fsl-hidden"));
}

#[test]
fn a_root_package_does_not_claim_the_harnesses_of_the_members_under_it() {
    let mut double = Double::new();
    let root = double.directory.path().to_owned();
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::write(root.join("src/lib.rs"), "fn root() {}\n").unwrap();
    std::fs::write(root.join("build.rs"), HARNESS).unwrap();
    double.packages.push((
        "fsl-root".to_owned(),
        root.join("Cargo.toml").display().to_string(),
        root.join("src/lib.rs").display().to_string(),
    ));
    double.run().expect("passing harnesses pass the gate");
    assert!(
        !double.calls().join("\n").contains("fsl-root"),
        "{:?}",
        double.calls()
    );
}

#[test]
fn a_workspace_without_a_harness_fails_the_gate() {
    let mut double = Double::new();
    double.packages.clear();
    double.crate_source("fsl-plain", "src/lib.rs", "fn plain() {}\n");
    let error = double
        .run()
        .expect_err("a gate that proves nothing must fail");
    assert!(matches!(error, Error::ProofsMetadata(_)), "{error}");
}

#[test]
fn a_missing_cargo_kani_is_an_error_naming_the_tool() {
    let double = Double::new();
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
    double.answer("fsl-replay", FAILED, 1);
    let error = double
        .run()
        .expect_err("a failed harness must fail the gate");
    assert!(
        matches!(&error, Error::ProofsFailed { package, .. } if package == "fsl-replay"),
        "{error}"
    );
    assert!(error.to_string().contains("close_dim_2"), "{error}");
}

#[test]
fn a_failure_count_fails_the_gate_even_when_cargo_exits_zero() {
    let double = Double::new();
    double.answer("fsl-walk-grow", FAILED, 0);
    let error = double
        .run()
        .expect_err("a failure count must fail the gate");
    assert!(
        matches!(&error, Error::ProofsFailed { package, .. } if package == "fsl-walk-grow"),
        "{error}"
    );
}

#[test]
fn a_crate_that_runs_zero_harnesses_fails_the_gate() {
    for output in [
        NO_HARNESSES,
        "",
        "Complete - 0 successfully verified harnesses, 0 failures, 0 total.\n",
    ] {
        let double = Double::new();
        double.answer("fsl-replay", output, 0);
        let error = double
            .run()
            .expect_err("a gate that proves nothing must fail");
        assert!(
            matches!(&error, Error::ProofsNoHarnesses { package } if package == "fsl-replay"),
            "{error}"
        );
    }
}

#[test]
fn the_real_workspace_discovery_includes_every_crate_that_holds_a_harness() {
    let packages =
        proof_packages(OsStr::new("cargo"), workspace()).expect("the workspace metadata reads");
    for expected in ["fsl-replay", "fsl-walk-grow", "fsl-eval"] {
        assert!(
            packages.iter().any(|package| package == expected),
            "{expected} holds Kani harnesses: {packages:?}"
        );
    }
    assert!(
        packages.iter().all(|package| package != "xtask"),
        "the gate's own sources are not harnesses: {packages:?}"
    );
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
