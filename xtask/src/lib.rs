// SPDX-License-Identifier: AGPL-3.0-or-later
//! Workspace `xtask`: developer process tools and product-backed gates.
//! Source policy checks live in `tools/arch-lint`; shipped qualification lives
//! in `fsl-qualification`.
//! `refinement` holds the refinement gates (`cargo xtask refinement versioning`
//! and `cargo xtask refinement layering`).
//! `definition_scan` backs its source-check tests.
#![forbid(unsafe_code)]

pub mod backend_agreement;
pub mod clean_clone;
pub mod conformance;
pub mod consumer_facades;
pub mod definition_scan;
pub mod error;
pub mod examples_check;
pub mod facade_tests;
pub mod feature_scope;
pub mod merge_gate_recipe;
pub mod parity;
pub mod pin_check;
pub mod proofs;
pub mod published_fspec;
pub mod refinement;
pub mod release;
pub mod seam_probe;
pub mod test_suites;
pub mod typed_identifiers;

/// Test helpers shared by the unit tests.
#[cfg(test)]
mod test_support {
    /// A temporary directory whose path is already canonical. macOS reports
    /// `$TMPDIR` under the `/var` symlink while the tools under test print
    /// the resolved `/private/var` path, so comparing paths needs the
    /// resolved one from the start.
    pub(crate) fn tempdir() -> tempfile::TempDir {
        let base = std::env::temp_dir()
            .canonicalize()
            .expect("canonical temp dir");
        tempfile::tempdir_in(base).expect("tempdir")
    }
}

#[cfg(test)]
mod ci_clean_build_tests;

#[cfg(test)]
mod ci_feature_lane_tests;

#[cfg(test)]
mod ci_spec_validation_tests;

#[cfg(test)]
mod proofs_tests;

#[cfg(test)]
mod ignored_reason_tests;
pub use error::{Error, Result};

/// What a command produced: the text it writes to stdout and the exit code
/// it ends with. `main`'s one exit function turns it into the process exit.
#[derive(Debug)]
pub struct Outcome {
    /// The text written to stdout.
    pub stdout: String,
    /// The process exit code.
    pub code: u8,
}

impl Outcome {
    /// A gate that passed: its summary and exit code 0.
    pub fn success(stdout: String) -> Self {
        Self { stdout, code: 0 }
    }
}
