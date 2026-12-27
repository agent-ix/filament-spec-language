//! Positive tool evidence read in the scope of its actual monitored launch.

use std::{ffi::OsStr, fs::File, io::Read, path::Path};

use filament_process_runner::{
    process::{ProcessError, ProcessOutcome, ProcessRequest, ProcessRun},
    proof::ProofBudget,
};
use fsl_replay_base::proof_result::VerusProofTool;
use ix_trace_rs::implements;
use serde_json::Value;

use super::{LinkedMemberLaunch, LinkedMemberObservation, LinkedMemberReport, ObservationKind};

mod kani;
pub mod kani_report;
pub use kani::{
    run_kani_members, KaniCapturedReport, KaniLaunchMembers, KaniLaunchResult, KaniLaunchSelection,
    KaniWitnessMember,
};
mod registration;
pub mod versions;
pub use registration::{RegisteredProofTool, CBMC_RELEASE, KANI_RELEASE, VERUS_TOOLCHAIN};

/// The qualified Verus release used by the linked proof runner.
pub const VERUS_VERSION: &str = "0.2026.11.02.8bf68ee";

/// Why the selected Verus member did not yield a launch observation.
#[derive(Debug)]
pub enum VerusLaunchRefusal {
    /// The original source, function and actual verifier options did not join.
    Source,
    /// The original proof stopped before launching the verifier.
    Stopped,
    /// The selected verifier could not be run or reaped by the shared monitor.
    Process(ProcessError),
}

/// The raw process outcome and any positive evidence sealed by the launch.
pub struct VerusLaunchResult {
    /// The actual record, including typed refusal and diagnostics.
    pub run: ProcessRun,
    /// Custody of this member's completed report, including unproved outcomes.
    pub observation: Option<LinkedMemberObservation>,
    /// Proof evidence exists only for the expected function under the checked release.
    pub proof: Option<LinkedMemberReport>,
}

/// Check and launch the exact selected Verus artifact through its original resource owner.
#[implements("FSpec-FR-331-AC-91", "FSpec-FR-833-AC-27")]
pub fn run_verus_member(
    member: LinkedMemberLaunch<'_>,
    request: ProcessRequest,
    tool: RegisteredProofTool<'_>,
) -> Result<VerusLaunchResult, VerusLaunchRefusal> {
    let budget = tool.budget();
    if !member.uses_original_budget(budget.memory()) || !tool.permits_verus(&request.executable) {
        return Err(VerusLaunchRefusal::Source);
    }
    let function = member.verus_function.ok_or(VerusLaunchRefusal::Source)?;
    let (method, container) = function.split_last().ok_or(VerusLaunchRefusal::Source)?;
    let (_, module) = container.split_last().ok_or(VerusLaunchRefusal::Source)?;
    let module = module.join("::");
    let (source, options) = request
        .arguments
        .split_first()
        .ok_or(VerusLaunchRefusal::Source)?;
    if !request.stdin.is_empty()
        || !member.contracts.is_empty()
        || !verus_options_match(options, &module, method)
        || !matches_source(Path::new(source), member.source.as_bytes(), budget)
    {
        return Err(VerusLaunchRefusal::Source);
    }
    let child = budget
        .child(request.limits.memory_bytes)
        .map_err(|_| VerusLaunchRefusal::Stopped)?;
    let run = child
        .run_process(request, &[OsStr::new("RUSTUP_TOOLCHAIN")])
        .map_err(VerusLaunchRefusal::Process)?;
    let observed = run.started
        && run.memory_enforcement_error.is_none()
        && matches!(
            run.outcome,
            ProcessOutcome::Completed {
                exit_code: Some(_),
                ..
            }
        )
        && budget.poll().is_ok()
        && run.arguments.first().is_some_and(|source| {
            matches_source(Path::new(source), member.source.as_bytes(), budget)
        });
    let observation = observed.then(|| member.observed(ObservationKind::Verus));
    let mut proof = None;
    if observed
        && matches!(
            run.outcome,
            ProcessOutcome::Completed {
                success: true,
                exit_code: Some(0),
                ..
            }
        )
    {
        let function: Vec<String> = function.iter().map(|part| part.to_string()).collect();
        let target = function.join("::");
        if let Some(summary) = run
            .stdout
            .as_deref()
            .and_then(|stdout| verus_success_summary(stdout, &target))
        {
            if summary["verus"]["version"].is_null() || summary["verus"]["version"] == VERUS_VERSION
            {
                if let Some(options) = run
                    .arguments
                    .iter()
                    .map(|arg| arg.to_str().map(str::to_owned))
                    .collect()
                {
                    proof = member
                        .complete_verus(
                            function,
                            VerusProofTool {
                                name: "verus".to_owned(),
                                version: VERUS_VERSION.to_owned(),
                                options,
                            },
                        )
                        .ok();
                }
            }
        }
    }
    let (proof, observation) = if budget.poll().is_ok() {
        (proof, observation)
    } else {
        (None, None)
    };
    Ok(VerusLaunchResult {
        run,
        proof,
        observation,
    })
}

fn verus_options_match(options: &[std::ffi::OsString], module: &str, method: &str) -> bool {
    let mut expected = vec!["--crate-type=lib", "--edition=2021", "--num-threads", "1"];
    if module.is_empty() {
        expected.push("--verify-root");
    } else {
        expected.extend(["--verify-only-module", module]);
    }
    expected.extend(["--verify-function", method, "--output-json"]);
    options
        .iter()
        .map(|argument| argument.as_os_str())
        .eq(expected.into_iter().map(OsStr::new))
}

fn matches_source(path: &Path, expected: &[u8], budget: &ProofBudget) -> bool {
    let Ok(mut file) = File::open(path) else {
        return false;
    };
    let mut actual = [0; 4096];
    for chunk in expected.chunks(actual.len()) {
        let actual = &mut actual[..chunk.len()];
        if budget.poll().is_err() || file.read_exact(actual).is_err() || actual != chunk {
            return false;
        }
    }
    matches!(file.read(&mut actual[..1]), Ok(0))
}

/// Recognize the selected positive Verus summary for the runner's classified outcome.
pub fn recognized_verus_success(
    stdout: &[u8],
    verify_module: &str,
    selected_function: &str,
) -> bool {
    !verify_module.is_empty()
        && !verify_module.chars().any(char::is_whitespace)
        && verus_success_summary(stdout, selected_function).is_some()
}

fn verus_success_summary(stdout: &[u8], selected_function: &str) -> Option<Value> {
    if selected_function.is_empty() || selected_function.chars().any(char::is_whitespace) {
        return None;
    }
    let summary: Value = serde_json::from_slice(stdout).ok()?;
    let results = &summary["verification-results"];
    let qualified = format!("lib::{selected_function}");
    let details = summary["func-details"].as_object()?;
    let target = details.get(&qualified)?;
    let notes_clear = target["obligation_proof_notes"]
        .as_array()
        .is_some_and(Vec::is_empty)
        && target["failed_proof_notes"]
            .as_array()
            .is_some_and(Vec::is_empty);
    (results["is-verifying-entire-crate"] == false
        && results["verified"].as_u64() == Some(1)
        && results["errors"].as_u64() == Some(0)
        && notes_clear)
        .then_some(summary)
}
