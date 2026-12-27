// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-1022: build typed `export_evidence` result documents from evidence settlement.

use super::artifact::ARTIFACT_LIMIT;
use super::settle::SettlementError;
use super::Assembled;
use filament_exact::{CancelCause, StopCause, StopRecord};
use filament_process_runner::proof::ProofBudget;
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

/// An evidence outcome document and its process exit code.
#[derive(Clone, Debug, PartialEq)]
pub struct EvidenceOutcome {
    exit_code: u8,
    document: Value,
}

impl EvidenceOutcome {
    /// The process exit code for the settled evidence result.
    pub const fn exit_code(&self) -> u8 {
        self.exit_code
    }

    /// The complete `export_evidence` result document.
    pub fn document(&self) -> &Value {
        &self.document
    }

    /// The complete result document, for the command wire adapter to wrap.
    pub fn into_document(self) -> Value {
        self.document
    }

    /// Transfer the host's recorded versions into the terminal wire value.
    pub(super) fn with_tool_versions(mut self, versions: Map<String, Value>) -> Self {
        let tools = self
            .document
            .get_mut("trust_base")
            .and_then(|trust| trust.get_mut("tools"))
            .expect("evidence outcomes always have a tool trust base");
        *tools = Value::Object(versions);
        self
    }
}

#[derive(Clone, Copy)]
struct ResultContext<'a> {
    member: &'a Value,
    assembled: &'a Assembled,
    versions: &'a Value,
    mapper_version: &'a str,
}

/// Build the typed result for a failed version probe or a probe budget stop.
#[implements("FR-1022-AC-19", "FR-1022-AC-20")]
pub fn probe_failure(
    member: &Value,
    assembled: &Assembled,
    failure: &crate::tools::ToolUnavailable,
    limits: fsl_replay::spine::EvidenceLimits,
    versions: &Value,
    mapper_version: &str,
) -> EvidenceOutcome {
    if let Some(setting) = failure.limit {
        let value = match setting {
            "export_evidence.max_wall_time" => limits.max_wall_time,
            "export_evidence.max_memory" => limits.max_memory,
            "export_evidence.max_output" => limits.max_output,
            _ => 0,
        };
        incomplete(member, assembled, setting, value, versions, mapper_version)
    } else {
        unavailable(
            member,
            assembled,
            failure.tool,
            &failure.reason,
            versions,
            mapper_version,
        )
    }
}

/// Build a settled, non-verdict result while preserving the bound export.
#[implements("FR-1022-AC-15", "FR-1022-AC-20", "FR-1022-AC-22")]
pub fn unavailable(
    member: &Value,
    assembled: &Assembled,
    tool: &str,
    reason: &str,
    versions: &Value,
    mapper_version: &str,
) -> EvidenceOutcome {
    result(
        ResultContext {
            member,
            assembled,
            versions,
            mapper_version,
        },
        21,
        "unsupported",
        "tool-unavailable",
        tool,
        reason,
    )
}

/// Build the typed refusal used for an admitted backend with no projection.
#[implements("FR-1022-AC-23")]
pub fn unsupported_projection(
    member: &Value,
    assembled: &Assembled,
    tool: &str,
    mapper_version: &str,
) -> EvidenceOutcome {
    let versions = json!({});
    result(
        ResultContext {
            member,
            assembled,
            versions: &versions,
            mapper_version,
        },
        21,
        "unsupported",
        "unsupported-requested-capability",
        tool,
        "this tool has no export-evidence projection",
    )
}

/// Build the accepted complete proof/model-check result.
#[implements("FR-1022-AC-14", "FR-1022-AC-17", "FR-1022-AC-22")]
pub(crate) fn proved(
    member: &Value,
    assembled: &Assembled,
    bounds: &[(String, String)],
    versions: &Value,
    mapper_version: &str,
) -> EvidenceOutcome {
    settled(
        ResultContext {
            member,
            assembled,
            versions,
            mapper_version,
        },
        0,
        "proved",
        Some(json!("decisive-witness")),
        if bounds.is_empty() {
            json!({"kind": "unbounded"})
        } else {
            json!({"kind": "bounded", "by": bounds})
        },
        json!([]),
    )
}

/// Build the accepted TLC result after the trace reproduces natively.
#[implements("FR-1022-AC-18", "FR-1022-AC-22")]
pub(crate) fn refuted(
    member: &Value,
    assembled: &Assembled,
    versions: &Value,
    mapper_version: &str,
) -> EvidenceOutcome {
    settled(
        ResultContext {
            member,
            assembled,
            versions,
            mapper_version,
        },
        10,
        "refuted",
        Some(json!({"kind": "native-replay"})),
        Value::Null,
        json!([]),
    )
}

/// Build a proved Lean result with the copied proof content digest.
#[implements("FR-1022-AC-1", "FR-1022-AC-14", "FR-1022-AC-22")]
pub(crate) fn proved_with_olean(
    member: &Value,
    assembled: &Assembled,
    versions: &Value,
    proof_olean_sha256: &str,
    mapper_version: &str,
) -> EvidenceOutcome {
    let mut result = settled(
        ResultContext {
            member,
            assembled,
            versions,
            mapper_version,
        },
        0,
        "proved",
        Some(json!("decisive-witness")),
        json!({"kind": "unbounded"}),
        json!([]),
    );
    if let Some(trust_base) = result.document.get_mut("trust_base") {
        trust_base["proof_olean_sha256"] = json!(proof_olean_sha256);
        trust_base["olean_loader"] = json!("untrusted-input");
    }
    result
}

/// Build an inconclusive observation, never a verdict, when no trace can be replayed natively.
#[implements("FR-1022-AC-18", "FR-1022-AC-22")]
pub(crate) fn inconclusive(
    member: &Value,
    assembled: &Assembled,
    reason: &str,
    versions: &Value,
    mapper_version: &str,
) -> EvidenceOutcome {
    settled(
        ResultContext {
            member,
            assembled,
            versions,
            mapper_version,
        },
        22,
        "inconclusive",
        None,
        Value::Null,
        json!([{"code": "non-reproducing-observation", "message": reason}]),
    )
}

/// Build a post-probe tool failure without projecting it to a verdict.
#[implements("FR-1022-AC-17", "FR-1022-AC-20", "FR-1022-AC-22")]
pub(crate) fn failed(
    member: &Value,
    assembled: &Assembled,
    tool: &str,
    reason: &str,
    versions: &Value,
    mapper_version: &str,
) -> EvidenceOutcome {
    result(
        ResultContext {
            member,
            assembled,
            versions,
            mapper_version,
        },
        30,
        "failed",
        "tool-failure",
        tool,
        reason,
    )
}

/// Build the common incomplete settlement for a shared budget limit.
#[implements("FR-1022-AC-19", "FR-1022-AC-22")]
pub(crate) fn incomplete(
    member: &Value,
    assembled: &Assembled,
    setting: &str,
    value: u64,
    versions: &Value,
    mapper_version: &str,
) -> EvidenceOutcome {
    EvidenceOutcome {
        exit_code: 22,
        document: json!({
            "obligation": member.get("obligation").cloned().unwrap_or(Value::Null),
            "tool": member.get("tool").cloned().unwrap_or(Value::Null),
            "value": "incomplete",
            "certification": "trusted",
            "basis": Value::Null,
            "extent": Value::Null,
            "assumptions": [],
            "trust_base": {
                "mapper": {"name": "fsl-command", "version": mapper_version},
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
        }),
    }
}

/// Settle an observed stop from Lean's existing proof budget before returning
/// a later preparation, inspection, or launch result.
#[implements("FR-1022-AC-19")]
pub(crate) fn proof_stop(
    member: &Value,
    assembled: &Assembled,
    proof: &ProofBudget,
    stop: &StopRecord,
    limits: fsl_replay::spine::EvidenceLimits,
    versions: &Value,
    mapper_version: &str,
) -> Result<EvidenceOutcome, SettlementError> {
    let (setting, ceiling) = match stop.cause {
        StopCause::Cancelled => return Err(SettlementError::Cancelled(CancelCause::Requested)),
        StopCause::Deadline if !proof.timed_out() => {
            return Err(SettlementError::Cancelled(CancelCause::Deadline));
        }
        StopCause::Deadline => ("export_evidence.max_wall_time", limits.max_wall_time),
        StopCause::StorageLimit if stop.setting == Some("proof.output_bytes") => {
            ("export_evidence.max_output", limits.max_output)
        }
        StopCause::StorageLimit => ("export_evidence.max_memory", limits.max_memory),
        StopCause::InputLimit if stop.setting == Some(ARTIFACT_LIMIT) => {
            (ARTIFACT_LIMIT, limits.max_artifact)
        }
        cause => {
            return Err(SettlementError::ExportMapper {
                construct: "export_evidence".to_owned(),
                reason: format!("unexpected stop while preparing Lean evidence: {cause:?}"),
            })
        }
    };
    Ok(incomplete(
        member,
        assembled,
        setting,
        ceiling,
        versions,
        mapper_version,
    ))
}

fn result(
    context: ResultContext<'_>,
    exit_code: u8,
    value: &str,
    cause: &str,
    tool: &str,
    reason: &str,
) -> EvidenceOutcome {
    let package = context
        .assembled
        .export
        .get("package")
        .cloned()
        .unwrap_or(Value::Null);
    let document = json!({
        "obligation": context.member.get("obligation").cloned().unwrap_or(Value::Null),
        "tool": tool,
        "value": value,
        "certification": "trusted",
        "basis": Value::Null,
        "extent": Value::Null,
        "assumptions": [],
        "trust_base": {
            "mapper": {"name": "fsl-command", "version": context.mapper_version},
            "tools": context.versions,
        },
        "package": package,
        "export": context.member.get("export").cloned().unwrap_or(Value::Null),
        "diagnostics": [{"code": cause, "message": reason}],
    });
    EvidenceOutcome {
        exit_code,
        document,
    }
}

#[implements("FR-1022-AC-14", "FR-1022-AC-22")]
fn settled(
    context: ResultContext<'_>,
    exit_code: u8,
    value: &str,
    basis: Option<Value>,
    extent: Value,
    diagnostics: Value,
) -> EvidenceOutcome {
    let obligation = context
        .member
        .get("obligation")
        .and_then(Value::as_str)
        .unwrap_or_default();
    let assumptions = context.assembled.export["records"]
        .as_array()
        .and_then(|records| {
            records
                .iter()
                .find(|record| record.get("obligation").and_then(Value::as_str) == Some(obligation))
        })
        .and_then(|record| record.get("conditions"))
        .cloned()
        .unwrap_or_else(|| json!([]));
    let export_request = context.member.get("export").cloned().unwrap_or_else(|| {
        json!({
            "profile": context.assembled.export["package"]["target_profile"],
            "obligations": [obligation],
            "minimum_fidelity": "any"
        })
    });
    let document = json!({
        "obligation": obligation,
        "tool": context.member.get("tool").cloned().unwrap_or(Value::Null),
        "value": value,
        "certification": "trusted",
        "basis": basis,
        "extent": extent,
        "assumptions": assumptions,
        "trust_base": {
            "mapper": {"name": "fsl-command", "version": context.mapper_version},
            "tools": context.versions,
        },
        "package": context.assembled.export.get("package").cloned().unwrap_or(Value::Null),
        "export": export_request,
        "diagnostics": diagnostics,
    });
    EvidenceOutcome {
        exit_code,
        document,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1022-AC-14", "FR-1022-AC-19", "FR-1022-AC-22")]
    fn lean_terminal_tool_versions_keep_their_original_storage() {
        let version = "Lean version reported by the tool".to_owned();
        let allocation = version.as_ptr();
        let versions = Map::from_iter([("lean".to_owned(), Value::String(version))]);
        let outcome = EvidenceOutcome {
            exit_code: 0,
            document: json!({
                "trust_base": {
                    "mapper": {"name": "fsl-command", "version": "test"},
                    "tools": null,
                    "olean_loader": "untrusted-input"
                }
            }),
        };

        let outcome = outcome.with_tool_versions(versions);
        let trust = &outcome.document()["trust_base"];
        let version = trust["tools"]["lean"].as_str().unwrap();
        assert_eq!(version, "Lean version reported by the tool");
        assert!(std::ptr::eq(version.as_ptr(), allocation));
        assert_eq!(trust["mapper"]["version"], "test");
        assert_eq!(trust["olean_loader"], "untrusted-input");
    }
}
