// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lift a spec bundle to Semantic IR 2.0.0 document bytes through FCD's real
//! `lift`, for the tests that need a lifted document as their input.
//!
//! `lift` (FCD FR-099) writes its document to a required output path, so each
//! call gives it a scratch directory that is removed on return.

use std::fmt;
use std::path::{Path, PathBuf};

use agent_ix_extraction_frontend::lift::{lift, LiftOutcome, LiftRequest};
use agent_ix_extraction_frontend::{Diagnostic, Refusal};

/// FCD `lift` did not produce a document.
#[derive(Debug)]
pub enum LiftFailure {
    /// FCD refused the bundle outright (parse, manifest or module failure).
    Refused(Refusal),
    /// FCD produced at least one blocking diagnostic; no document was written.
    Blocked(Vec<Diagnostic>),
}

impl fmt::Display for LiftFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refused(refusal) => write!(f, "bundle refused: {refusal}"),
            Self::Blocked(diagnostics) => {
                write!(
                    f,
                    "{} blocking diagnostic(s): {diagnostics:?}",
                    diagnostics.len()
                )
            }
        }
    }
}

/// Lift one spec bundle to Semantic IR 2.0.0 document bytes.
pub fn lift_document(bundle_root: &Path, module_roots: &[PathBuf]) -> Result<Vec<u8>, LiftFailure> {
    let scratch = tempfile::tempdir().expect("a scratch directory for lift output");
    let request = LiftRequest {
        bundle_root: bundle_root.to_path_buf(),
        module_roots: module_roots.to_vec(),
        out: scratch.path().join("document.json"),
        diagnostics: None,
    };
    match lift(&request) {
        LiftOutcome::Refused(refusal) => Err(LiftFailure::Refused(refusal)),
        LiftOutcome::Blocked { diagnostics } => Err(LiftFailure::Blocked(diagnostics)),
        LiftOutcome::Written { document, .. } => Ok(document),
    }
}
