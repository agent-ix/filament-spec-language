// SPDX-License-Identifier: AGPL-3.0-or-later
//! One typed adapter from evidence settlement to the native run value.

use super::super::Assembled;
use crate::command::{NativeResult, RunResult};
use ix_trace_rs::implements;
use serde_json::{json, Value};

/// Build the typed result for a failed version probe or a probe budget stop.
#[implements("FR-1022-AC-19", "FR-1022-AC-20")]
pub(super) fn probe_failure(
    member: &Value,
    assembled: &Assembled,
    failure: &super::super::tools::ToolUnavailable,
    limits: fsl_replay::spine::EvidenceLimits,
    versions: &Value,
) -> RunResult {
    if let Some(setting) = failure.limit {
        let value = match setting {
            "export_evidence.max_wall_time" => limits.max_wall_time,
            "export_evidence.max_memory" => limits.max_memory,
            "export_evidence.max_output" => limits.max_output,
            _ => 0,
        };
        incomplete(member, assembled, setting, value, versions)
    } else {
        unavailable(member, assembled, failure.tool, &failure.reason, versions)
    }
}

/// Build a settled, non-verdict result while preserving the bound export.
#[implements("FR-1022-AC-15", "FR-1022-AC-20", "FR-1022-AC-22")]
pub(super) fn unavailable(
    member: &Value,
    assembled: &Assembled,
    tool: &str,
    reason: &str,
    versions: &Value,
) -> RunResult {
    result(
        member,
        assembled,
        21,
        "unsupported",
        "tool-unavailable",
        tool,
        reason,
        versions,
    )
}

/// Build the typed refusal used for an admitted backend with no projection.
#[implements("FR-1022-AC-23")]
pub(super) fn unsupported_projection(
    member: &Value,
    assembled: &Assembled,
    tool: &str,
) -> RunResult {
    result(
        member,
        assembled,
        21,
        "unsupported",
        "unsupported-requested-capability",
        tool,
        "this tool has no export-evidence projection",
        &json!({}),
    )
}

/// Build the accepted complete proof/model-check result.
#[implements("FR-1022-AC-14", "FR-1022-AC-17", "FR-1022-AC-22")]
pub(super) fn proved(
    member: &Value,
    assembled: &Assembled,
    bounds: &[(String, String)],
    versions: &Value,
) -> RunResult {
    settled(
        member,
        assembled,
        0,
        "proved",
        Some(json!("decisive-witness")),
        if bounds.is_empty() {
            json!({"kind": "unbounded"})
        } else {
            json!({"kind": "bounded", "by": bounds})
        },
        versions,
        json!([]),
    )
}

/// Build the accepted TLC result after the trace reproduces natively.
#[implements("FR-1022-AC-18", "FR-1022-AC-22")]
pub(super) fn refuted(member: &Value, assembled: &Assembled, versions: &Value) -> RunResult {
    settled(
        member,
        assembled,
        10,
        "refuted",
        Some(json!({"kind": "native-replay"})),
        Value::Null,
        versions,
        json!([]),
    )
}

/// Build a proved Lean result with the copied proof content digest.
#[implements("FR-1022-AC-1", "FR-1022-AC-14", "FR-1022-AC-22")]
pub(super) fn proved_with_olean(
    member: &Value,
    assembled: &Assembled,
    versions: &Value,
    proof_olean_sha256: &str,
) -> RunResult {
    let mut result = settled(
        member,
        assembled,
        0,
        "proved",
        Some(json!("decisive-witness")),
        json!({"kind": "unbounded"}),
        versions,
        json!([]),
    );
    if let Some(trust_base) = result
        .value
        .as_value_mut()
        .get_mut("export_evidence")
        .and_then(|document| document.get_mut("trust_base"))
    {
        trust_base["proof_olean_sha256"] = json!(proof_olean_sha256);
        trust_base["olean_loader"] = json!("untrusted-input");
    }
    result
}

/// Build an inconclusive observation, never a verdict, when no trace can be
/// replayed natively.
#[implements("FR-1022-AC-18", "FR-1022-AC-22")]
pub(super) fn inconclusive(
    member: &Value,
    assembled: &Assembled,
    reason: &str,
    versions: &Value,
) -> RunResult {
    settled(
        member,
        assembled,
        22,
        "inconclusive",
        None,
        Value::Null,
        versions,
        json!([{"code": "non-reproducing-observation", "message": reason}]),
    )
}

/// Build a post-probe tool failure without projecting it to a verdict.
#[implements("FR-1022-AC-17", "FR-1022-AC-20", "FR-1022-AC-22")]
pub(super) fn failed(
    member: &Value,
    assembled: &Assembled,
    tool: &str,
    reason: &str,
    versions: &Value,
) -> RunResult {
    result(
        member,
        assembled,
        30,
        "failed",
        "tool-failure",
        tool,
        reason,
        versions,
    )
}

/// Build the common incomplete settlement for a shared budget limit.
#[implements("FR-1022-AC-19", "FR-1022-AC-22")]
pub(super) fn incomplete(
    member: &Value,
    assembled: &Assembled,
    setting: &str,
    value: u64,
    versions: &Value,
) -> RunResult {
    let document = json!({
        "obligation": member.get("obligation").cloned().unwrap_or(Value::Null),
        "tool": member.get("tool").cloned().unwrap_or(Value::Null),
        "value": "incomplete",
        "certification": "trusted",
        "basis": Value::Null,
        "extent": Value::Null,
        "assumptions": [],
        "trust_base": {
            "mapper": {"name": "fsl-command", "version": env!("CARGO_PKG_VERSION")},
        "tools": versions,
        },
        "package": assembled.export.get("package").cloned().unwrap_or(Value::Null),
        "export": member.get("export").cloned().unwrap_or(Value::Null),
        "diagnostics": [{
            "code": "limit-reached",
            "limit": setting.rsplit('.').next().unwrap_or(setting),
            "value": value,
            "setting": setting,
        }],
    });
    RunResult {
        exit_code: 22,
        value: NativeResult::export_document(json!({"export_evidence": document})),
        outcome: None,
        requirements: None,
        sources: crate::Sources::default(),
    }
}

fn result(
    member: &Value,
    assembled: &Assembled,
    exit_code: u8,
    value: &str,
    cause: &str,
    tool: &str,
    reason: &str,
    versions: &Value,
) -> RunResult {
    let package = assembled
        .export
        .get("package")
        .cloned()
        .unwrap_or(Value::Null);
    let document = json!({
        "obligation": member.get("obligation").cloned().unwrap_or(Value::Null),
        "tool": tool,
        "value": value,
        "certification": "trusted",
        "basis": Value::Null,
        "extent": Value::Null,
        "assumptions": [],
        "trust_base": {
            "mapper": {"name": "fsl-command", "version": env!("CARGO_PKG_VERSION")},
            "tools": versions,
        },
        "package": package,
        "export": member.get("export").cloned().unwrap_or(Value::Null),
        "diagnostics": [{"code": cause, "message": reason}],
    });
    RunResult {
        exit_code,
        value: NativeResult::export_document(json!({"export_evidence": document})),
        outcome: None,
        requirements: None,
        sources: crate::Sources::default(),
    }
}

#[implements("FR-1022-AC-14", "FR-1022-AC-22")]
fn settled(
    member: &Value,
    assembled: &Assembled,
    exit_code: u8,
    value: &str,
    basis: Option<Value>,
    extent: Value,
    versions: &Value,
    diagnostics: Value,
) -> RunResult {
    let obligation = member
        .get("obligation")
        .and_then(Value::as_str)
        .unwrap_or_default();
    let assumptions = assembled.export["records"]
        .as_array()
        .and_then(|records| {
            records
                .iter()
                .find(|record| record.get("obligation").and_then(Value::as_str) == Some(obligation))
        })
        .and_then(|record| record.get("conditions"))
        .cloned()
        .unwrap_or_else(|| json!([]));
    let export_request = member.get("export").cloned().unwrap_or_else(|| {
        json!({
            "profile": assembled.export["package"]["target_profile"],
            "obligations": [obligation],
            "minimum_fidelity": "any"
        })
    });
    let document = json!({
        "obligation": obligation,
        "tool": member.get("tool").cloned().unwrap_or(Value::Null),
        "value": value,
        "certification": "trusted",
        "basis": basis,
        "extent": extent,
        "assumptions": assumptions,
        "trust_base": {
            "mapper": {"name": "fsl-command", "version": env!("CARGO_PKG_VERSION")},
            "tools": versions,
        },
        "package": assembled.export.get("package").cloned().unwrap_or(Value::Null),
        "export": export_request,
        "diagnostics": diagnostics,
    });
    RunResult {
        exit_code,
        value: NativeResult::export_document(json!({"export_evidence": document})),
        outcome: None,
        requirements: None,
        sources: crate::Sources::default(),
    }
}
