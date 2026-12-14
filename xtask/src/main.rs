// SPDX-License-Identifier: AGPL-3.0-or-later
//! `cargo xtask <command>`: the workspace's developer gates and release tools.
//!
//! - `ci`, `conformance`, `examples-check`, `test-suites <lane>`: CI lanes and
//!   the conformance and example corpora;
//! - `seam-probe`, `facade-tests`, `consumer-facades`, `typed-identifiers`,
//!   `pin-check`: workspace structure and dependency checks;
//! - `refinement versioning <corpus>`, `refinement layering <corpus>`: the
//!   refinement gates;
//! - `qualify`, `parity`, `backend-agreement`: product qualification and
//!   backend agreement;
//! - `proofs`: runs the workspace's Kani harnesses;
//! - `merge-gate-recipe --workspace <path> <changed-path>...`: prints the test
//!   commands for a set of changed paths;
//! - `clean-clone-check`, `release-check`, `tag-release`: release gates.
//!
//! Run it with no command for the usage text.
#![forbid(unsafe_code)]

use std::ffi::OsString;
use std::io::{self, Write};
use std::path::Path;
use std::path::PathBuf;
use std::process::ExitCode;

use ix_trace_rs::implements;
use xtask::{
    backend_agreement, clean_clone, conformance, consumer_facades,
    error::{Error, Result},
    examples_check, facade_tests, merge_gate_recipe, parity, pin_check, proofs, refinement,
    release, seam_probe, test_suites, Outcome,
};

#[implements("FR-567-AC-9", "FR-567-AC-10", "FR-567-AC-11")]
fn run_qualification(operands: &[OsString]) -> Result<Outcome> {
    let fspec = xtask::published_fspec::directory("proposals/");
    let backends: [fsl_qualification::BackendEntry<'_>; 1] = [(
        filament_eval::ExecutionBackendChoice::Jit,
        &fsl_jit::Jit,
        Some(fsl_jit::coverage()),
    )];
    let inputs = fsl_qualification::qualify::QualifyInputs::new(
        PathBuf::from(fspec.path()),
        operands.to_vec(),
    );
    let execution = fsl_qualification::qualify::execute_with_backends(&inputs, &backends)?;
    Ok(Outcome {
        stdout: execution.outcome.stdout,
        code: execution.outcome.code,
    })
}

const USAGE: &str = "usage: cargo xtask seam-probe\n       \
                     cargo xtask test-suites <lane> [<cargo test args>]\n       \
                     cargo xtask conformance\n       cargo xtask backend-agreement --corpus <dir> [--capability <id>]... [--limit <setting>=<value>]... [--text]\n       \
                     cargo xtask ci\n       cargo xtask examples-check\n       cargo xtask refinement versioning <corpus>\n       \
                     cargo xtask pin-check [--manifest <Cargo.toml-or-directory>]\n       cargo xtask proofs\n       cargo xtask refinement layering <corpus>\n       \
                     cargo xtask refinement layering <corpus>\n       \
                     cargo xtask qualify [--corpus <dir>] [--capability <id>]... [--limit <setting>=<value>]... [--text]\n       \
                     cargo xtask parity [--corpus <dir>]\n       \
                     cargo xtask facade-tests [--tests <dir>] [--inventory <file>]\n       \
                     cargo xtask consumer-facades [--bindings <file>] [--inventory <file>]\n       \
                     cargo xtask merge-gate-recipe --workspace <path> [--preflight] <changed-path>...\n       \\
                     cargo xtask typed-identifiers\n       cargo xtask clean-clone-check\n       cargo xtask release-check\n       cargo xtask tag-release";

#[ix_trace_rs::string_edge]
#[implements("NFR-018-AC-1", "NFR-018-AC-2", "NFR-018-AC-3")]
fn run(arguments: &[OsString]) -> Result<Outcome> {
    let Some((command, operands)) = arguments.split_first() else {
        return Err(Error::Usage(USAGE));
    };
    let command = command.to_str().ok_or(Error::Usage(USAGE))?;
    let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask is one level under the workspace root")
        .to_path_buf();
    if command == "typed-identifiers" {
        if !operands.is_empty() {
            return Err(Error::Usage(USAGE));
        }
        return xtask::typed_identifiers::run(&workspace_root);
    }
    if command == "test-suites" {
        return test_suites::run(&workspace_root, operands).map(Outcome::success);
    }
    if command == "facade-tests" {
        return facade_tests::run(&workspace_root, operands);
    }
    if command == "refinement" {
        return refinement::run(&workspace_root, operands);
    }
    if command == "qualify" {
        return run_qualification(operands);
    }
    if command == "parity" {
        return parity::run(operands);
    }
    if command == "backend-agreement" {
        return backend_agreement::run(operands);
    }
    if command == "proofs" {
        return proofs::run(&workspace_root, operands);
    }
    if command == "pin-check" {
        return pin_check::run(&workspace_root, operands);
    }
    if command == "consumer-facades" {
        return consumer_facades::run(&workspace_root, operands);
    }
    if command == "merge-gate-recipe" {
        return merge_gate_recipe::run(&workspace_root, operands).map(Outcome::success);
    }
    if command == "clean-clone-check" {
        if !operands.is_empty() {
            return Err(Error::Usage(USAGE));
        }
        return Ok(clean_clone::run(&workspace_root));
    }
    if command == "release-check" {
        if !operands.is_empty() {
            return Err(Error::Usage(USAGE));
        }
        let tag = std::env::var("TAG").map_err(|_| Error::Usage(USAGE))?;
        return Ok(release::release_check(&workspace_root, &tag));
    }
    if command == "tag-release" {
        if !operands.is_empty() {
            return Err(Error::Usage(USAGE));
        }
        let tag = std::env::var("TAG").map_err(|_| Error::Usage(USAGE))?;
        return Ok(release::tag_release(&workspace_root, &tag));
    }
    if !operands.is_empty() {
        return Err(Error::Usage(USAGE));
    }
    let summary = match command {
        "seam-probe" => seam_probe::run(&workspace_root),
        "conformance" => conformance::run(&workspace_root),
        "ci" => conformance::run_ci(&workspace_root),
        "examples-check" => examples_check::run(&workspace_root),
        _ => Err(Error::Usage(USAGE)),
    };
    summary.map(Outcome::success)
}

/// The one exit function: writes what a command produced to stdout and
/// chooses the process exit code. A command that ran exits with its
/// [`Outcome`]'s code; one that failed exits with its error's code.
fn exit(result: Result<Outcome>) -> ExitCode {
    match result {
        Ok(outcome) => match write!(io::stdout().lock(), "{}", outcome.stdout) {
            Ok(()) => ExitCode::from(outcome.code),
            Err(error) => {
                let _ = writeln!(io::stderr().lock(), "io: cannot write summary: {error}");
                ExitCode::from(2)
            }
        },
        Err(error) => {
            let _ = writeln!(io::stderr().lock(), "{error}");
            ExitCode::from(error.exit_code())
        }
    }
}

fn main() -> ExitCode {
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    exit(run(&arguments))
}
