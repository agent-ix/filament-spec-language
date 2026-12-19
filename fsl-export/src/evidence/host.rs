// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host-selected evidence tool execution after the command edge admits inputs.

use super::settle::SettlementError;
use super::{outcome, settle, Assembled};
use crate::tools::{self, EvidenceBudget, HostTools, Sandbox, SandboxInvocation, SandboxRun, Tool};
use ix_trace_rs::implements;
use serde_json::{Map, Value};
use std::{collections::BTreeMap, ffi::OsString, path::Path};

/// Run the selected evidence tool after the edge has admitted the request and
/// re-derived its export. Artifact and trace files are read only after host
/// tool admission, matching the native command route's established order.
#[implements(
    "FR-1022-AC-3",
    "FR-1022-AC-4",
    "FR-1022-AC-6",
    "FR-1022-AC-20",
    "FR-1022-AC-23"
)]
pub fn run_with_host(
    directory: &Path,
    member: &Value,
    body: &Map<String, Value>,
    assembled: &Assembled,
    host: &HostTools,
    limits: fsl_replay::spine::EvidenceLimits,
    mapper_version: &str,
) -> Result<outcome::EvidenceOutcome, SettlementError> {
    let cancel = &assembled.replay().cancel;
    if let Some(cause) = cancel.cause() {
        return Err(SettlementError::Cancelled(cause));
    }
    let tool_name = body.get("tool").and_then(Value::as_str).unwrap_or_default();
    if matches!(tool_name, "apalache" | "tlaps") {
        return Ok(outcome::unsupported_projection(
            member,
            assembled,
            tool_name,
            mapper_version,
        ));
    }
    let selected = match tool_name {
        "tlc" => Tool::Tlc,
        "lean" => Tool::Lean,
        _ => {
            return Err(SettlementError::ExportRequest {
                member: "/tool".to_owned(),
                cause: "invalid-value",
                reason: "expected tlc, apalache, tlaps or lean".to_owned(),
            })
        }
    };
    let mut budget =
        EvidenceBudget::new(limits.max_wall_time, limits.max_memory, limits.max_output)
            .with_cancel(cancel);
    let sandbox = match Sandbox::new() {
        Ok(sandbox) => sandbox,
        Err(error) => {
            return Ok(outcome::unavailable(
                member,
                assembled,
                "sandbox",
                &format!("cannot create private run directory: {error}"),
                &serde_json::json!({}),
                mapper_version,
            ))
        }
    };
    let probed = match tools::probe_with_budget(selected, host, &sandbox, &mut budget) {
        Ok(probed) => probed,
        Err(unavailable) => {
            if let Some(cause) = unavailable.cancelled {
                return Err(SettlementError::Cancelled(cause));
            }
            return Ok(outcome::probe_failure(
                member,
                assembled,
                &unavailable,
                limits,
                &serde_json::json!({}),
                mapper_version,
            ));
        }
    };
    let mut versions = Map::new();
    versions.insert(
        tool_name.to_owned(),
        Value::String(probed.version().to_owned()),
    );
    let mut checker_probed = None;
    let mut sandbox_probed = None;
    if selected == Tool::Lean {
        let checker =
            match tools::probe_with_budget(Tool::Lean4Checker, host, &sandbox, &mut budget) {
                Ok(checker) if checker.version() == probed.version() => checker,
                Ok(checker) => {
                    return Ok(outcome::unavailable(
                        member,
                        assembled,
                        "lean4checker",
                        &format!(
                            "checker release {:?} differs from Lean release {:?}",
                            checker.version(),
                            probed.version()
                        ),
                        &Value::Object(versions),
                        mapper_version,
                    ))
                }
                Err(unavailable) => {
                    if let Some(cause) = unavailable.cancelled {
                        return Err(SettlementError::Cancelled(cause));
                    }
                    return Ok(outcome::probe_failure(
                        member,
                        assembled,
                        &unavailable,
                        limits,
                        &Value::Object(versions),
                        mapper_version,
                    ));
                }
            };
        checker_probed = Some(checker.clone());
        versions.insert(
            "lean4checker".to_owned(),
            Value::String(checker.version().to_owned()),
        );
        let sandbox_tool =
            match tools::probe_with_budget(Tool::Bubblewrap, host, &sandbox, &mut budget) {
                Ok(tool) => tool,
                Err(unavailable) => {
                    if let Some(cause) = unavailable.cancelled {
                        return Err(SettlementError::Cancelled(cause));
                    }
                    return Ok(outcome::probe_failure(
                        member,
                        assembled,
                        &unavailable,
                        limits,
                        &Value::Object(versions),
                        mapper_version,
                    ));
                }
            };
        sandbox_probed = Some(sandbox_tool.clone());
        versions.insert(
            "sandbox".to_owned(),
            Value::String(sandbox_tool.version().to_owned()),
        );
        let probe_dir = sandbox.path().join("probe");
        std::fs::create_dir(&probe_dir).map_err(|error| SettlementError::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: format!("cannot create the sandbox probe directory: {error}"),
        })?;
        let search = host.lean_search_path();
        let environment = host.lean_environment(&search);
        let version_args = [OsString::from("--version")];
        for (runtime, expected, label) in [
            (&probed, probed.version(), "lean"),
            (&checker, checker.version(), "lean4checker"),
        ] {
            match tools::run_sandboxed(
                SandboxInvocation::new(
                    &sandbox_tool,
                    runtime,
                    &version_args,
                    sandbox.path(),
                    &probe_dir,
                    host,
                    &environment,
                ),
                &mut budget,
            ) {
                SandboxRun::Run(tools::RunEnd::Exited {
                    code: Some(0),
                    stdout,
                    stderr,
                }) if format!(
                    "{}{}",
                    String::from_utf8_lossy(&stdout),
                    String::from_utf8_lossy(&stderr)
                )
                .trim()
                    == expected => {}
                SandboxRun::Run(end) => {
                    let reason = match end {
                        tools::RunEnd::Cancelled(cause) => {
                            return Err(SettlementError::Cancelled(cause))
                        }
                        tools::RunEnd::WallExceeded => {
                            "sandboxed version probe exceeded the shared deadline".to_owned()
                        }
                        tools::RunEnd::MemoryExceeded => {
                            "sandboxed version probe exceeded the process-group RSS cap".to_owned()
                        }
                        tools::RunEnd::OutputExceeded => {
                            "sandboxed version probe exceeded the aggregate output cap".to_owned()
                        }
                        tools::RunEnd::Exited {
                            code,
                            stdout,
                            stderr,
                        } => format!(
                            "sandboxed {label} version probe exited {code:?}: {}{}",
                            String::from_utf8_lossy(&stdout),
                            String::from_utf8_lossy(&stderr)
                        ),
                    };
                    return Ok(outcome::unavailable(
                        member,
                        assembled,
                        "sandbox",
                        &reason,
                        &Value::Object(versions),
                        mapper_version,
                    ));
                }
                SandboxRun::Unavailable(reason) => {
                    return Ok(outcome::unavailable(
                        member,
                        assembled,
                        "sandbox",
                        &reason,
                        &Value::Object(versions),
                        mapper_version,
                    ));
                }
            }
        }
    } else if selected == Tool::Tlc {
        if let Err(unavailable) = tools::probe_tlc_json_trace(&probed, &sandbox, &mut budget) {
            if let Some(cause) = unavailable.cancelled {
                return Err(SettlementError::Cancelled(cause));
            }
            return Ok(outcome::probe_failure(
                member,
                assembled,
                &unavailable,
                limits,
                &Value::Object(versions),
                mapper_version,
            ));
        }
    }
    let versions = Value::Object(versions);
    let inputs = read_artifact_inputs(directory, body, limits.max_artifact, cancel)?;
    if let Some(cause) = cancel.cause() {
        return Err(SettlementError::Cancelled(cause));
    }
    let context = settle::SettleContext::new(
        member,
        assembled,
        &inputs,
        &probed,
        &sandbox,
        &mut budget,
        &versions,
        limits,
        mapper_version,
        checker_probed.as_ref(),
        sandbox_probed.as_ref(),
        host,
    );
    match selected {
        Tool::Tlc => settle::settle_tlc(context),
        Tool::Lean => settle::settle_lean(context),
        Tool::Lean4Checker | Tool::Bubblewrap => Err(SettlementError::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: "an internal helper tool cannot settle evidence".to_owned(),
        }),
    }
}

fn read_artifact_inputs(
    directory: &Path,
    body: &Map<String, Value>,
    maximum: u64,
    cancel: &filament_exact::Cancel,
) -> Result<BTreeMap<String, Vec<u8>>, SettlementError> {
    let mut inputs = BTreeMap::new();
    for name in ["artifact", "trace"] {
        if let Some(path) = body.get(name).and_then(Value::as_str) {
            let bytes = super::artifact::read_with_cancel(directory, path, maximum, cancel)
                .map_err(|error| {
                    if let Some(cause) = error.cancelled() {
                        return SettlementError::Cancelled(cause);
                    }
                    SettlementError::ExportRequest {
                        member: format!("/{name}"),
                        cause: "invalid-value",
                        reason: error.to_string(),
                    }
                })?;
            inputs.insert(name.to_owned(), bytes);
        }
    }
    Ok(inputs)
}
