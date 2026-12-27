// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only temporary view of the published FSpec corpus.

use tempfile::TempDir;

/// A test candidate that declares JIT and delegates its semantics to the interpreter.
pub struct InterpreterBackedJit;

impl fsl_eval::execution::ExecutionBackend for InterpreterBackedJit {
    fn backend_kind(&self) -> filament_eval::ExecutionBackendChoice {
        filament_eval::ExecutionBackendChoice::Jit
    }

    type Prepared<'p> = fsl_eval::execution::InterpreterPrepared<'p>;

    fn prepare<'p>(
        &self,
        package: &'p fsl_package::CheckedPackage,
        entries: &[fsl_eval::execution::EntrySelection],
        limits: &fsl_eval::execution::PrepareLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self::Prepared<'p>, fsl_eval::execution::PrepareFailure> {
        fsl_eval::execution::Interpreter.prepare(package, entries, limits, cancel)
    }
}

/// Create a temporary directory whose path is already canonical.
pub(crate) fn tempdir() -> TempDir {
    let base = std::env::temp_dir()
        .canonicalize()
        .expect("canonical temp dir");
    tempfile::tempdir_in(base).expect("temporary directory is available")
}

/// Materialize the pinned specification's files under `prefix` for qualification tests.
pub fn published_files_dir(prefix: &str) -> TempDir {
    let directory = tempfile::tempdir().expect("a temporary FSpec view is available");
    for (path, bytes) in filament_specification::published_files(prefix) {
        let target = directory.path().join(path);
        std::fs::create_dir_all(target.parent().expect("published file has a parent"))
            .expect("temporary FSpec directories are writable");
        std::fs::write(target, bytes).expect("temporary FSpec files are writable");
    }
    directory
}

/// Published FSpec corpus checking helpers used by the acceptance suite.
#[cfg(any(test, feature = "test-support"))]
pub mod fspec_standard;

/// Registry entries for known published FSpec fixture gaps.
#[cfg(any(test, feature = "test-support"))]
pub mod fspec_pending;
