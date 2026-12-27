// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1022 evidence containment for Lean, its checker and their host probes.

use std::{
    ffi::OsString,
    num::NonZeroU64,
    path::Path,
    time::{Duration, Instant},
};

use filament_exact::{Cancel, CancelCause, StopCause, StopRecord, StorageLease};
#[cfg(target_os = "linux")]
use filament_exact::{Needed, StopNeeded, StopUnit};
use filament_process_runner::proof::{ProofBudget, ProofCeilings};
#[cfg(target_os = "linux")]
use filament_process_runner::{
    launch::{LaunchOutcome, ProofLaunchOptions},
    owners::LaunchOwners,
};

use super::{Probed, RunEnd, SandboxRun};

/// The proof budget originating at Lean host evidence admission.
pub(super) struct ProofEvidenceBudget {
    proof: ProofBudget,
    versions: Vec<StorageLease>,
    #[cfg(target_os = "linux")]
    capture: Option<StorageLease>,
}

impl ProofEvidenceBudget {
    /// Bind the evidence row to the original route cancellation handle.
    pub(super) fn new(wall_seconds: u64, memory_bytes: u64, cancel: &Cancel) -> Self {
        let ceilings = ProofCeilings {
            memory_bytes: NonZeroU64::new(memory_bytes).unwrap_or(NonZeroU64::MIN),
            wall_clock: Duration::from_secs(wall_seconds),
        };
        Self {
            proof: ProofBudget::new(Instant::now(), ceilings, None, Some(memory_bytes), cancel),
            versions: Vec::new(),
            #[cfg(target_os = "linux")]
            capture: None,
        }
    }

    pub(super) fn owner(&self) -> &ProofBudget {
        &self.proof
    }

    pub(super) fn retain_version(&mut self, bytes: usize) -> Result<(), RunEnd> {
        match self.proof.retain(u64::try_from(bytes).unwrap_or(u64::MAX)) {
            Ok(storage) => {
                self.versions.push(storage);
                Ok(())
            }
            Err(stop) => Err(stopped(&self.proof, stop)),
        }
    }

    /// Launch a probe or sandbox invocation inside the shared proof containment.
    #[cfg(target_os = "linux")]
    pub(super) fn run(
        &mut self,
        tool: &Probed,
        arguments: &[OsString],
        cwd: &Path,
        output_remaining: usize,
    ) -> SandboxRun {
        use std::{num::NonZeroUsize, process::Command};

        if let Err(stop) = self.proof.poll() {
            return SandboxRun::Run(stopped(&self.proof, stop));
        }
        let Some(output) = NonZeroUsize::new(output_remaining) else {
            let stop = StopRecord::limit(
                StopCause::StorageLimit,
                "proof.output_bytes",
                0,
                StopNeeded {
                    amount: Needed::from_size(1),
                    unit: StopUnit::Bytes,
                },
            )
            .expect("the named proof output ceiling is a storage bound");
            return SandboxRun::Run(stopped(&self.proof, self.proof.stop(stop)));
        };
        // Cumulative capture can retain earlier versions or diagnostics while
        // reading either pipe. Charge its full allowance once, before a child
        // claims the remaining memory for its tree.
        if self.capture.is_none() {
            let bytes = u64::try_from(output.get()).unwrap_or(u64::MAX);
            self.capture = match self.proof.retain(bytes) {
                Ok(capture) => Some(capture),
                Err(stop) => return SandboxRun::Run(stopped(&self.proof, stop)),
            };
        }
        let child = match self.proof.child(None) {
            Ok(child) => child,
            Err(stop) => return SandboxRun::Run(stopped(&self.proof, stop)),
        };
        let mut command = Command::new(&tool.executable);
        command.args(&tool.prefix).args(arguments).current_dir(cwd);
        let launch = child.launch(
            command,
            self.proof
                .deadline()
                .saturating_duration_since(Instant::now()),
            NonZeroUsize::MIN,
            ProofLaunchOptions {
                combined_output_bytes: Some(output),
                clear_environment: true,
                null_stdin: true,
            },
            &LaunchOwners::real(),
        );
        if let Some(stop) = self.proof.stopped() {
            return SandboxRun::Run(stopped(&self.proof, stop));
        }
        match launch {
            Ok(launch) => proof_outcome(launch.outcome),
            Err(error) => SandboxRun::Unavailable(format!(
                "could not run the child under proof containment: {error}"
            )),
        }
    }

    /// Preserve route stops and refuse execution on hosts without this sandbox.
    #[cfg(not(target_os = "linux"))]
    pub(super) fn run(&mut self, _: &Probed, _: &[OsString], _: &Path, _: usize) -> SandboxRun {
        match self.proof.poll() {
            Ok(()) => SandboxRun::Unavailable(
                "Lean proof containment is unavailable on this host".to_owned(),
            ),
            Err(stop) => SandboxRun::Run(stopped(&self.proof, stop)),
        }
    }
}

#[cfg(target_os = "linux")]
fn proof_outcome(outcome: LaunchOutcome) -> SandboxRun {
    let end = match outcome {
        LaunchOutcome::Completed {
            exit_code, streams, ..
        } => RunEnd::Exited {
            code: exit_code,
            stdout: streams.stdout,
            stderr: streams.stderr,
        },
        LaunchOutcome::MemoryObservationFailed {
            terminating_signal: Some(_),
            streams,
            ..
        } => RunEnd::Exited {
            code: None,
            stdout: streams.stdout,
            stderr: streams.stderr,
        },
        LaunchOutcome::Cancelled { source } => RunEnd::Cancelled(source),
        LaunchOutcome::TimedOut => RunEnd::WallExceeded,
        LaunchOutcome::MemoryLimitExceeded => RunEnd::MemoryExceeded,
        LaunchOutcome::OutputOverLimit { .. } => RunEnd::OutputExceeded,
        LaunchOutcome::OutputUnread { detail, .. } => refused(detail),
        LaunchOutcome::MemoryEnforcementUnavailable { detail }
        | LaunchOutcome::MemoryObservationFailed { detail, .. } => {
            return SandboxRun::Unavailable(detail);
        }
    };
    SandboxRun::Run(end)
}

fn refused(detail: String) -> RunEnd {
    RunEnd::Exited {
        code: None,
        stdout: Vec::new(),
        stderr: detail.into_bytes(),
    }
}

pub(super) fn stopped(proof: &ProofBudget, stop: &StopRecord) -> RunEnd {
    match stop.cause {
        StopCause::Cancelled => RunEnd::Cancelled(CancelCause::Requested),
        StopCause::Deadline if proof.timed_out() => RunEnd::WallExceeded,
        StopCause::Deadline => RunEnd::Cancelled(CancelCause::Deadline),
        StopCause::StorageLimit if stop.setting == Some("proof.output_bytes") => {
            RunEnd::OutputExceeded
        }
        StopCause::StorageLimit => RunEnd::MemoryExceeded,
        StopCause::ValueLimit
        | StopCause::SearchLimit
        | StopCause::LiveFrames
        | StopCause::InputLimit => {
            refused("the proof stopped before completing the evidence phase".to_owned())
        }
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use filament_process_runner::launch::CapturedStreams;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1022-AC-13", "FR-1022-AC-19")]
    fn proof_child_signal_remains_a_completed_run() {
        for outcome in [
            LaunchOutcome::Completed {
                exited_successfully: false,
                exit_code: None,
                terminating_signal: Some(11),
                streams: CapturedStreams::default(),
            },
            LaunchOutcome::MemoryObservationFailed {
                detail: "the child exited by signal with no memory limit event".to_owned(),
                terminating_signal: Some(11),
                streams: CapturedStreams::default(),
            },
        ] {
            assert!(matches!(
                proof_outcome(outcome),
                SandboxRun::Run(RunEnd::Exited { code: None, .. }),
            ));
        }
        assert!(matches!(
            proof_outcome(LaunchOutcome::MemoryEnforcementUnavailable {
                detail: "no memory scope".to_owned(),
            }),
            SandboxRun::Unavailable(detail) if detail == "no memory scope",
        ));
    }

    #[test]
    #[trace("FR-1022-AC-19")]
    fn proof_child_limit_kills_remain_resource_stops() {
        assert!(matches!(
            proof_outcome(LaunchOutcome::TimedOut),
            SandboxRun::Run(RunEnd::WallExceeded),
        ));
        assert!(matches!(
            proof_outcome(LaunchOutcome::MemoryLimitExceeded),
            SandboxRun::Run(RunEnd::MemoryExceeded),
        ));
    }
}
