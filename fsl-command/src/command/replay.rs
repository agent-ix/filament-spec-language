// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-862: validates the `native-replay/2` request and returns an explicit
//! unsupported capability until replay joins the evaluator scheduler cohort.

use std::path::Path;

use fsl_foundation::wire_format::WireFormat;
use ix_trace_rs::implements;

use super::limits::CommandLimits;
use super::{accounting_binding, Result, RunCause, RunError, RunLimits, RunResult};
use crate::replay_request::RequestDefect;

impl From<RequestDefect> for RunCause {
    fn from(defect: RequestDefect) -> Self {
        Self::ReplayRequest(defect)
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

/// Whether `bytes` is an envelope of the `native-replay/2` format.
pub(super) fn is_replay_request(bytes: &[u8]) -> bool {
    matches!(
        accounting_binding::format(bytes),
        Some(WireFormat::ReplayRequest)
    )
}

/// FR-862: validate the `native-replay/2` request at `path` and refuse it
/// until the evaluator scheduler joins the accounting cohort.
///
/// # Errors
///
/// `invalid-request` for a caller built for another operation, malformed
/// request bindings, or an unsupported scheduler capability.
#[implements("FR-287-AC-15")]
pub fn replay_with_limits(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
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
    super::with_request_limits(operation, path, limits.request_bytes, |directory, bytes| {
        if let Some(format) = request_format(bytes) {
            if WireFormat::ReplayRequest.admit(&format).is_err() {
                return Err(RunCause::FormatNotRead {
                    message: format!(
                        "invalid request: format {format} is not read by replay; replay reads native-replay/2"
                    ),
                    accepted: vec![WireFormat::ReplayRequest.as_str()],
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
        )
    })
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

/// Reject the `native-replay/2` request before reading any package or byte
/// provision input.
#[implements("FR-286-AC-44")]
pub(super) fn run_bytes(
    _directory: &Path,
    _request_path: Option<&str>,
    bytes: &[u8],
    _dependent_bytes: usize,
    caller: &CommandLimits,
) -> Result<RunResult> {
    accounting_binding::refuse_unimplemented(
        bytes,
        WireFormat::ReplayRequest,
        caller.has_explicit_work(),
        "the replay route does not yet supply the accounting scheduler cohort",
    )?;
    Err(accounting_binding::unsupported_route(
        "the replay route does not yet supply the accounting scheduler cohort",
    ))
}

#[cfg(test)]
mod tests {
    use super::replay_with_limits;
    use crate::command::{AccountingRequestRefusal, CommandLimits, RunCause, RunLimits};
    use filament_semantic_value::catalog::Category;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-286-AC-44")]
    fn successor_replay_stops_before_opening_inputs_with_unsupported_exit() {
        let identity = "filament.value.accounting/v2";
        let request = serde_json::json!({
            "accounting_policy": identity,
            "profile_selections": [],
            "package": {},
            "dependencies": [],
            "replay_target": {},
            "source": {},
            "obligation_identity": {},
            "backend": "fsl",
            "state_environment": [],
            "accounting_limits": {"work_units": "1"},
            "stage_limits": {},
            "supplied_limits": null,
            "object_environment": null,
            "declared_domains": [],
            "byte_provision": []
        });
        let bytes = serde_json::to_vec(&serde_json::json!({
            "format": "native-replay/2",
            "accounting_policy": identity,
            "request": request
        }))
        .expect("request encodes");
        let directory = tempfile::tempdir().expect("temporary request directory");
        let path = directory.path().join("request.json");
        std::fs::write(&path, bytes).expect("request writes");

        let error = replay_with_limits(&path, RunLimits::default(), &CommandLimits::replay())
            .expect_err("the evaluator scheduler has not joined this route");

        assert!(matches!(
            &error.cause,
            RunCause::AccountingRequest {
                kind: AccountingRequestRefusal::Unsupported,
                ..
            }
        ));
        assert_eq!(error.category(), Category::Unsupported);
        assert_eq!(error.category().exit_code(), 21);
    }
}
