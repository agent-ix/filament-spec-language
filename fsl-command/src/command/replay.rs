// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-862: the `native-replay/1` request and the replay it runs. The
//! request's `request` member is FSpec FR-336's replay request mapping, read
//! by [`crate::replay_request::read`], and the replay is `fsl_replay::replay`
//! (FR-098).

use fsl_replay::settle::replay_result_function_json;
use std::path::Path;

use fsl_foundation::serde_object::Object;
use ix_trace_rs::implements;
use serde_json::{json, Value};

use super::analyze::deadline::{with_route_deadline, DeadlineCheckpoint};
use super::limits::CommandLimits;
use super::{
    check_file_count, intake_with_bytes, wire, FileCounts, NativeResult, Result, RunCause,
    RunError, RunLimits, RunResult,
};
use crate::replay_request::RequestDefect;
use filament_exact::Cancel;
use std::time::Duration;

impl From<RequestDefect> for RunCause {
    fn from(defect: RequestDefect) -> Self {
        Self::ReplayRequest(defect)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::CancelCause;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-276-AC-7")]
    fn a_replay_deadline_before_admission_is_not_a_verdict() {
        let cancel = Cancel::new();
        let deadline = super::super::analyze::deadline::RouteDeadline::start(
            &cancel,
            std::time::Duration::from_secs(60),
        );
        cancel.cancel(CancelCause::Deadline);
        let failure = run_bytes(
            Path::new("."),
            Some("replay.json"),
            b"{}",
            1024,
            &CommandLimits::replay(),
            &cancel,
            &deadline,
        );
        assert!(
            matches!(failure, Err(RunCause::Replay(failure))
                if matches!(&failure.refusal, fsl_replay::ReplayRefusal::Stopped(record)
                    if record.cause == fsl_foundation::stop_record::StopCause::Deadline))
        );
    }
}

/// A replay that `fsl_replay::replay` refused, with the outcome document
/// FR-286 gives that refusal.
#[derive(Debug)]
pub struct ReplayFailure {
    /// FR-098's refusal.
    pub refusal: fsl_replay::ReplayRefusal,
    /// The `replay` outcome document of the refusal.
    pub outcome: fsl_replay::OutcomeDocument,
}

impl ReplayFailure {
    #[implements("FSpec-FR-461-AC-1")]
    pub(super) fn refusal_document(&self) -> fsl_replay::OutcomeDocument {
        use fsl_replay::{OutcomeDiagnostic, OutcomeDocument, OutcomeLocus, ReplayRefusal};

        if matches!(
            &self.refusal,
            ReplayRefusal::Stopped(record)
                if matches!(record.cause, fsl_foundation::stop_record::StopCause::Cancelled | fsl_foundation::stop_record::StopCause::Deadline)
        ) && matches!(
            self.outcome
                .diagnostics()
                .first()
                .and_then(OutcomeDiagnostic::locus),
            Some(OutcomeLocus::Input { .. })
        ) {
            return OutcomeDocument::new(
                fsl_replay::Operation::Replay,
                None,
                self.refusal.code().category(),
            )
            .with_diagnostics(self.outcome.diagnostics().to_vec());
        }

        // Only the original command document knows which request the wire
        // pointer belongs to. Keep its path when replaying the E4 projection.
        let path = match &self.refusal {
            ReplayRefusal::Recompile {
                refusal,
                pointer: Some(_),
            }
            | ReplayRefusal::RecompileWithProtocolResults {
                refusal,
                pointer: Some(_),
                ..
            } if refusal
                .limit()
                .is_some_and(|limit| limit.setting().is_emission_limit()) =>
            {
                match self
                    .outcome
                    .diagnostics()
                    .first()
                    .and_then(OutcomeDiagnostic::locus)
                {
                    Some(OutcomeLocus::Document { path, .. }) => path.as_deref(),
                    _ => None,
                }
            }
            _ => None,
        };
        OutcomeDocument::from_replay_refusal_at(&self.refusal, path)
    }
}

/// Whether `bytes` is an envelope of the `native-replay/1` format.
pub(super) fn is_replay_request(bytes: &[u8]) -> bool {
    #[derive(serde::Deserialize)]
    struct Peek {
        format: String,
    }
    serde_json::from_slice::<Peek>(bytes).is_ok_and(|peek| {
        peek.format == fsl_foundation::wire_format::WireFormat::ReplayRequest.as_str()
    })
}

/// FR-862: replay the `native-replay/1` request at `path` under the caller's
/// byte ceilings and `caller`'s settings. `replay.input_bytes`
/// bounds the replay reads; every other set stage or accounting setting
/// replaces the request's own entry for it.
///
/// # Errors
///
/// `invalid-request` naming `limits` when `caller` was built for another
/// operation, before any work; the request file's read refusals, `invalid-request` naming `/format` for a request of another
/// format, and the replay request reader's and replay's own refusals.
#[implements("FR-287-AC-15")]
pub fn replay_with_limits(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
) -> std::result::Result<RunResult, Box<RunError>> {
    replay_with_limits_and_cancel(path, limits, caller, &Cancel::new())
}

/// Replay a third-party request under a finite deadline and the caller's
/// cancellation handle. The deadline starts before reading the request file.
///
/// # Errors
/// A located replay intake, admission, execution or publication refusal.
#[implements("FR-287-AC-15")]
pub fn replay_with_limits_and_cancel(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    cancel: &Cancel,
) -> std::result::Result<RunResult, Box<RunError>> {
    caller
        .require(super::limits::LimitedOperation::Replay)
        .map_err(|mismatch| {
            Box::new(RunError::new(
                fsl_replay::Operation::Replay,
                RunCause::ClauseRequest {
                    member: "limits".to_owned(),
                    reason: mismatch.to_string(),
                },
                crate::Sources::default(),
            ))
        })?;
    let operation = fsl_replay::Operation::Replay;
    with_route_deadline(
        cancel,
        Duration::from_millis(limits.deadline_ms(caller.deadline_ms())),
        |deadline| {
            super::with_request_limits(
                operation,
                path,
                limits.request_bytes,
                cancel,
                |directory, bytes| {
                    deadline.shorten(super::analyze::deadline::request_milliseconds(bytes)?);
                    if let Some(format) = request_format(bytes) {
                        if format != fsl_foundation::wire_format::WireFormat::ReplayRequest.as_str()
                        {
                            return Err(RunCause::FormatNotRead {
                    message: format!(
                        "invalid request: format {format} is not read by replay; replay reads native-replay/1"
                    ),
                    accepted: vec![fsl_foundation::wire_format::WireFormat::ReplayRequest.as_str()],
                });
                        }
                    }
                    super::request_shape::admit(super::request_shape::Family::Run, bytes)?;
                    run_bytes(
                        directory,
                        path.to_str(),
                        bytes,
                        limits.dependent_bytes,
                        caller,
                        cancel,
                        deadline,
                    )
                },
            )
        },
    )
}

/// The string `format` of the request document `bytes`, when it has one.
fn request_format(bytes: &[u8]) -> Option<String> {
    #[derive(serde::Deserialize)]
    struct Peek {
        format: String,
    }
    serde_json::from_slice::<Peek>(bytes)
        .ok()
        .map(|peek| peek.format)
}

/// Read the `native-replay/1` request `bytes`, whose byte provision files
/// resolve against `directory` under `dependent_bytes`, and replay it.
#[implements(
    "FR-862-AC-2",
    "FR-862-AC-3",
    "FR-862-AC-5",
    "FR-862-AC-6",
    "FR-862-AC-7",
    "FR-862-AC-8",
    "FR-862-AC-16"
)]
pub(super) fn run_bytes(
    directory: &Path,
    request_path: Option<&str>,
    bytes: &[u8],
    dependent_bytes: usize,
    caller: &CommandLimits,
    cancel: &Cancel,
    deadline: &super::analyze::deadline::RouteDeadline<'_>,
) -> Result<RunResult> {
    let limits = fsl_replay::ReplayLimits::default().with_input_bytes(caller.replay_input_bytes());
    let mut route_value_limits = fsl_replay_base::limits::default_value_limits();
    let mut route_stage_limits = std::collections::BTreeMap::new();
    caller.apply_to_replay(&mut route_stage_limits, &mut route_value_limits);
    let route_bounds = fsl_replay_spine::route::route_bounds(route_value_limits, cancel);
    let route_ctx =
        fsl_replay_spine::route::route_ctx(&route_bounds, filament_eval::StorageLimits::default());
    let cancelled = |cause| -> Result<ReplayFailure> {
        let record = route_ctx
            .portable_stop(filament_exact::Stop::Cancelled { cause }, None)
            .map_err(|failure| RunCause::NativeStop(failure.0))?;
        let refusal = fsl_replay::ReplayRefusal::Stopped(record);
        let outcome = fsl_replay::OutcomeDocument::from_replay_refusal_at(&refusal, request_path);
        Ok(ReplayFailure { refusal, outcome })
    };
    let poll = || {
        deadline.poll();
        if let Some(cause) = cancel.cause() {
            return Err(RunCause::Replay(Box::new(cancelled(cause)?)));
        }
        Ok(())
    };
    poll()?;
    let Object(envelope): Object<wire::Envelope<'_>> = serde_json::from_slice(bytes)?;
    let mut intake =
        intake_with_bytes(directory, FileCounts::default(), dependent_bytes)?.with_cancel(cancel);
    let mut files = 0_usize;
    let mut request = crate::replay_request::read(
        envelope.request.get().as_bytes(),
        limits.input_bytes,
        route_ctx.bounds(),
        route_ctx.builder(),
        |path, pointer| {
            deadline.poll_at(DeadlineCheckpoint::ReplayInput(files));
            if let Some(cause) = cancel.cause() {
                let ReplayFailure { refusal, outcome } = cancelled(cause)?;
                let diagnostics = outcome
                    .diagnostics()
                    .iter()
                    .cloned()
                    .map(|diagnostic| {
                        diagnostic.with_locus(Some(fsl_replay::OutcomeLocus::Input {
                            operand: request_path.unwrap_or(path).to_owned(),
                            member: Some(path.to_owned()),
                            pointer: Some(pointer.to_owned()),
                        }))
                    })
                    .collect();
                return Err(RunCause::Replay(Box::new(ReplayFailure {
                    refusal,
                    outcome: outcome.with_last_stage(None).with_diagnostics(diagnostics),
                })));
            }
            files = files.saturating_add(1);
            let read = check_file_count(FileCounts {
                programs: files,
                ..FileCounts::default()
            })
            .and_then(|()| {
                let remaining = intake.remaining;
                intake.file(path, remaining)
            });
            read.map_err(|cause| RunCause::ReplayBytes {
                bytes_path: path.to_owned(),
                cause: Box::new(cause),
            })
        },
        Vec::new(),
    )
    .map_err(|failure| match failure {
        crate::replay_request::ReplayRequestReadError::Request(defect) => {
            RunCause::ReplayRequest(defect)
        }
        crate::replay_request::ReplayRequestReadError::Stopped(stop) => {
            super::ctx_stop(&route_ctx, stop)
        }
        crate::replay_request::ReplayRequestReadError::Provider(cause) => cause,
    })?;
    poll()?;
    caller.apply_to_replay(&mut request.stage_limits, &mut request.value_limits);
    let replay_bounds = fsl_replay_spine::route::route_bounds(request.value_limits, cancel);
    let mut replay_ctx =
        fsl_replay_spine::route::route_ctx(&replay_bounds, filament_eval::StorageLimits::default());
    let replay_storage = replay_ctx.builder().clone();
    let mut output_owner = super::package_run::output_owner();
    let request = fsl_replay::decode_replay_request(request, limits);
    poll()?;
    let result = fsl_replay::replay(fsl_replay::ReplayJob::new_with_owner(
        request,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits,
        &mut replay_ctx,
        &mut output_owner,
        &replay_storage,
    ));
    match result {
        Ok(result) => {
            let storage = filament_exact::StorageBudget::new(
                filament_exact::StorageClass::Builder,
                caller.emit_output_bytes(),
            );
            let wire_limits =
                fsl_foundation::identity_text::WireLimits::new(route_ctx.bounds(), &storage);
            let row = replay_result_function_json(
                &result,
                Some(&mut output_owner),
                &wire_limits,
            )
            .map_err(|error| RunCause::ReplayOutput {
                row_position: 0,
                error: Box::pin(error),
            })?;
            let row: Value = serde_json::from_str(&row).map_err(RunCause::Output)?;
            let outcome = fsl_replay::OutcomeDocument::from_replay_with_row(&result, row.clone());
            let published = RunResult {
                exit_code: outcome.category().exit_code(),
                value: NativeResult::replay_document(json!({ "results": [row] })),
                outcome: Some(outcome),
                requirements: None,
                sources: crate::Sources::default(),
            };
            if let Some(cause) = deadline.commit_at(DeadlineCheckpoint::RunPublication) {
                return Err(RunCause::Replay(Box::new(cancelled(cause)?)));
            }
            Ok(published)
        }
        Err(refusal) => {
            let outcome =
                fsl_replay::OutcomeDocument::from_replay_refusal_at(&refusal, request_path);
            Err(RunCause::Replay(Box::new(ReplayFailure {
                refusal,
                outcome,
            })))
        }
    }
}
