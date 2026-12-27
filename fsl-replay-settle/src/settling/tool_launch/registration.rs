//! A configured executable and its two actual bounded probe observations.

use std::{
    fs, io,
    num::{NonZeroU64, NonZeroUsize},
    path::{Path, PathBuf},
    process::Command,
    str,
    time::Duration,
};

use filament_process_runner::{
    launch::{BoundedLaunch, LaunchOutcome, ProofLaunchOptions},
    owners::LaunchOwners,
    process::{ProcessError, ProcessFailurePhase, ProcessOutcome, ProcessRequest, ProcessRun},
    proof::ProofBudget,
    version::{ToolVersion, ToolVersionSet},
};
use ix_trace_rs::implements;

use super::{
    versions::{parse_kani_versions, parse_verus_versions},
    VERUS_VERSION,
};

/// The tested Kani launcher release.
pub const KANI_RELEASE: &str = "0.68.0";
/// The tested CBMC release paired with Kani.
pub const CBMC_RELEASE: &str = "6.11.0";
/// The tested Rust toolchain used by the linked Verus release.
pub const VERUS_TOOLCHAIN: &str = "1.99.1-x86_64-unknown-linux-gnu";

#[derive(Clone, Copy, Eq, PartialEq)]
enum Backend {
    Kani,
    Verus,
}

/// One selected executable with custody of its actual probe observations.
pub struct RegisteredProofTool<'a> {
    executable: PathBuf,
    resolved: PathBuf,
    metadata: fs::Metadata,
    backend: Backend,
    observations: [Option<ToolVersionSet>; 2],
    next: usize,
    budget: &'a ProofBudget,
}

impl<'a> RegisteredProofTool<'a> {
    /// Register the configured Kani launcher under the original item.
    pub fn kani(executable: &Path, budget: &'a ProofBudget) -> io::Result<Self> {
        Self::new(executable, Backend::Kani, budget)
    }

    /// Register the configured Verus verifier under the original item.
    pub fn verus(executable: &Path, budget: &'a ProofBudget) -> io::Result<Self> {
        Self::new(executable, Backend::Verus, budget)
    }

    fn new(executable: &Path, backend: Backend, budget: &'a ProofBudget) -> io::Result<Self> {
        budget.poll().map_err(|_| interrupted())?;
        let resolved = executable.canonicalize()?;
        let metadata = resolved.metadata()?;
        if !metadata.is_file() {
            return Err(invalid("registered tool is not a regular file"));
        }
        Ok(Self {
            executable: executable.to_owned(),
            resolved,
            metadata,
            backend,
            observations: [None, None],
            next: 0,
            budget,
        })
    }

    pub(super) const fn budget(&self) -> &'a ProofBudget {
        self.budget
    }

    /// Execute one of the two existing Kani version observations in the registered scope.
    #[implements("FSpec-FR-331-AC-93", "FSpec-FR-833-AC-26")]
    pub fn observe_kani(
        &mut self,
        wall_clock: Duration,
        memory: NonZeroU64,
        owners: &LaunchOwners,
    ) -> io::Result<BoundedLaunch> {
        self.require_probe(Backend::Kani)?;
        let mut command = Command::new(&self.executable);
        command.arg("--version");
        command.current_dir(
            self.executable
                .parent()
                .filter(|directory| !directory.as_os_str().is_empty())
                .map_or_else(std::env::temp_dir, Path::to_path_buf),
        );
        let child = self.budget.child(Some(memory)).map_err(|_| interrupted())?;
        let launch = child.launch(
            command,
            wall_clock,
            NonZeroUsize::MIN,
            ProofLaunchOptions::default(),
            owners,
        )?;
        let observed = match &launch.outcome {
            LaunchOutcome::Completed {
                exited_successfully: true,
                streams,
                ..
            } if launch.started
                && launch.memory_stop.is_none()
                && launch.memory.enforcement_error.is_none() =>
            {
                str::from_utf8(&streams.stdout)
                    .ok()
                    .and_then(parse_kani_versions)
            }
            _ => None,
        };
        self.publish(observed);
        Ok(launch)
    }

    /// Execute one of the two existing Verus version observations in the registered scope.
    #[implements("FSpec-FR-331-AC-93", "FSpec-FR-833-AC-26")]
    pub fn observe_verus(&mut self, request: ProcessRequest) -> Result<ProcessRun, ProcessError> {
        let selection = |source| ProcessError::Io {
            phase: ProcessFailurePhase::Selection,
            source,
        };
        self.require_probe(Backend::Verus).map_err(selection)?;
        if request.executable != self.executable
            || request.arguments != ["--version"]
            || !request.stdin.is_empty()
        {
            return Err(selection(invalid("invalid Verus version command")));
        }
        let child = self
            .budget
            .child(request.limits.memory_bytes)
            .map_err(|_| selection(interrupted()))?;
        let run = child.run_process(request, &[std::ffi::OsStr::new("RUSTUP_TOOLCHAIN")])?;
        let observed = if run.started
            && run.memory_enforcement_error.is_none()
            && matches!(
                run.outcome,
                ProcessOutcome::Completed {
                    success: true,
                    exit_code: Some(0),
                    ..
                }
            ) {
            run.stdout.as_deref().and_then(parse_verus_versions)
        } else {
            None
        };
        self.publish(observed);
        Ok(run)
    }

    fn require_probe(&self, backend: Backend) -> io::Result<()> {
        if self.next == self.observations.len()
            || self.backend != backend
            || !self.same_executable(&self.executable)
        {
            return Err(invalid("tool selection or probe order changed"));
        }
        Ok(())
    }

    fn publish(&mut self, observed: Option<ToolVersionSet>) {
        self.observations[self.next] = observed;
        self.next += 1;
    }

    fn same_executable(&self, executable: &Path) -> bool {
        self.executable == executable
            && executable
                .canonicalize()
                .is_ok_and(|current| current == self.resolved)
            && self
                .resolved
                .metadata()
                .is_ok_and(|metadata| same_file(&metadata, &self.metadata))
    }

    fn permits(&self, executable: &Path, backend: Backend, expected: ToolVersionSet) -> bool {
        self.backend == backend
            && self.same_executable(executable)
            && self.budget.poll().is_ok()
            && self
                .observations
                .iter()
                .all(|observed| observed.as_ref() == Some(&expected))
    }

    pub(super) fn permits_kani(&self, executable: &Path) -> bool {
        self.permits(
            executable,
            Backend::Kani,
            ToolVersionSet::new([
                ToolVersion::new("Kani", KANI_RELEASE),
                ToolVersion::new("CBMC", CBMC_RELEASE),
            ]),
        )
    }

    pub(super) fn permits_verus(&self, executable: &Path) -> bool {
        self.permits(
            executable,
            Backend::Verus,
            ToolVersionSet::new([
                ToolVersion::new("Verus", VERUS_VERSION),
                ToolVersion::new("Rust toolchain", VERUS_TOOLCHAIN),
            ]),
        )
    }
}

fn invalid(detail: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, detail)
}

fn interrupted() -> io::Error {
    io::Error::from(io::ErrorKind::Interrupted)
}

fn same_file(current: &fs::Metadata, selected: &fs::Metadata) -> bool {
    use std::os::unix::fs::MetadataExt;
    current.dev() == selected.dev()
        && current.ino() == selected.ino()
        && current.len() == selected.len()
        && current
            .modified()
            .ok()
            .zip(selected.modified().ok())
            .is_some_and(|(current, selected)| current == selected)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ix_trace_rs::trace("FSpec-FR-331-AC-93", "FSpec-FR-833-AC-26")]
    fn registered_proof_tool_rejects_unobserved_or_substituted_tools() {
        let executable = std::env::current_exe().unwrap();
        let cancel = filament_exact::Cancel::new();
        let budget = ProofBudget::new(
            std::time::Instant::now(),
            Default::default(),
            None,
            None,
            &cancel,
        );
        let qualifying = || {
            parse_kani_versions(&format!(
                "Kani Rust Verifier {KANI_RELEASE} (cargo plugin)\nCBMC {CBMC_RELEASE}\n"
            ))
        };
        let mut registered = RegisteredProofTool::kani(&executable, &budget).unwrap();
        assert!(!registered.permits_kani(&executable));
        registered.publish(qualifying());
        assert!(!registered.permits_kani(&executable));
        registered.publish(parse_kani_versions(
            "Kani Rust Verifier 1.0.0 (cargo plugin)\nCBMC 6.11.0\n",
        ));
        assert!(!registered.permits_kani(&executable));

        let mut registered = RegisteredProofTool::kani(&executable, &budget).unwrap();
        registered.publish(qualifying());
        registered.publish(qualifying());
        assert!(registered.permits_kani(&executable));
        assert!(!registered.permits_verus(&executable));
        assert!(!registered.permits_kani(Path::new("another-executable")));
        assert!(registered.require_probe(Backend::Kani).is_err());
    }
}
