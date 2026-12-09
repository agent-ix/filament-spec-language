// SPDX-License-Identifier: AGPL-3.0-or-later
//! Adapt producer-owned evidence documents to the native command result.

use crate::command::{NativeResult, RunResult};
use fsl_export::evidence::{outcome::EvidenceOutcome, Assembled};
use serde_json::{json, Value};

pub(super) fn command_result(outcome: EvidenceOutcome) -> RunResult {
    let exit_code = outcome.exit_code();
    RunResult {
        exit_code,
        value: NativeResult::export_document(json!({
            "export_evidence": outcome.into_document()
        })),
        outcome: None,
        requirements: None,
        sources: crate::Sources::default(),
    }
}

pub(super) fn probe_failure(
    member: &Value,
    assembled: &Assembled,
    failure: &fsl_export::tools::ToolUnavailable,
    limits: fsl_replay::spine::EvidenceLimits,
    versions: &Value,
) -> RunResult {
    command_result(fsl_export::evidence::outcome::probe_failure(
        member,
        assembled,
        failure,
        limits,
        versions,
        env!("CARGO_PKG_VERSION"),
    ))
}

pub(super) fn unavailable(
    member: &Value,
    assembled: &Assembled,
    tool: &str,
    reason: &str,
    versions: &Value,
) -> RunResult {
    command_result(fsl_export::evidence::outcome::unavailable(
        member,
        assembled,
        tool,
        reason,
        versions,
        env!("CARGO_PKG_VERSION"),
    ))
}

pub(super) fn unsupported_projection(
    member: &Value,
    assembled: &Assembled,
    tool: &str,
) -> RunResult {
    command_result(fsl_export::evidence::outcome::unsupported_projection(
        member,
        assembled,
        tool,
        env!("CARGO_PKG_VERSION"),
    ))
}
