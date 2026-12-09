// SPDX-License-Identifier: AGPL-3.0-or-later
//! Adapt producer-owned evidence documents to the native command result.

use crate::command::{NativeResult, RunResult};
use fsl_export::evidence::{outcome::EvidenceOutcome, Assembled};
use serde_json::{json, Value};

fn command_result(outcome: EvidenceOutcome) -> RunResult {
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

pub(super) fn proved(
    member: &Value,
    assembled: &Assembled,
    bounds: &[(String, String)],
    versions: &Value,
) -> RunResult {
    command_result(fsl_export::evidence::outcome::proved(
        member,
        assembled,
        bounds,
        versions,
        env!("CARGO_PKG_VERSION"),
    ))
}

pub(super) fn refuted(member: &Value, assembled: &Assembled, versions: &Value) -> RunResult {
    command_result(fsl_export::evidence::outcome::refuted(
        member,
        assembled,
        versions,
        env!("CARGO_PKG_VERSION"),
    ))
}

pub(super) fn proved_with_olean(
    member: &Value,
    assembled: &Assembled,
    versions: &Value,
    proof_olean_sha256: &str,
) -> RunResult {
    command_result(fsl_export::evidence::outcome::proved_with_olean(
        member,
        assembled,
        versions,
        proof_olean_sha256,
        env!("CARGO_PKG_VERSION"),
    ))
}

pub(super) fn inconclusive(
    member: &Value,
    assembled: &Assembled,
    reason: &str,
    versions: &Value,
) -> RunResult {
    command_result(fsl_export::evidence::outcome::inconclusive(
        member,
        assembled,
        reason,
        versions,
        env!("CARGO_PKG_VERSION"),
    ))
}

pub(super) fn failed(
    member: &Value,
    assembled: &Assembled,
    tool: &str,
    reason: &str,
    versions: &Value,
) -> RunResult {
    command_result(fsl_export::evidence::outcome::failed(
        member,
        assembled,
        tool,
        reason,
        versions,
        env!("CARGO_PKG_VERSION"),
    ))
}

pub(super) fn incomplete(
    member: &Value,
    assembled: &Assembled,
    setting: &str,
    value: u64,
    versions: &Value,
) -> RunResult {
    command_result(fsl_export::evidence::outcome::incomplete(
        member,
        assembled,
        setting,
        value,
        versions,
        env!("CARGO_PKG_VERSION"),
    ))
}
