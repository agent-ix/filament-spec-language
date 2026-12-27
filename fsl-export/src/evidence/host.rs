// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host-selected evidence tool execution after the command edge admits inputs.

use super::artifact::LeanArtifact;
use super::settle::SettlementError;
use super::{outcome, settle, Assembled};
use crate::tools::{self, EvidenceBudget, HostTools, Sandbox, SandboxInvocation, SandboxRun, Tool};
use filament_exact::StorageLease;
use filament_process_runner::proof::{ProofBudget, PROOF_MEMORY_BYTES, PROOF_WALL_CLOCK};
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
    "FR-1022-AC-19",
    "FR-1022-AC-20",
    "FR-1022-AC-23"
)]
pub fn run_with_host(
    directory: &Path,
    member: &Value,
    body: &Map<String, Value>,
    assembled: &Assembled,
    host: &HostTools,
    mut limits: fsl_replay::spine::EvidenceLimits,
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
    let mut budget = if selected == Tool::Lean {
        // Report the same effective ceiling that the shared proof budget enforces.
        limits.max_wall_time = limits.max_wall_time.min(PROOF_WALL_CLOCK.as_secs());
        limits.max_memory = limits.max_memory.min(PROOF_MEMORY_BYTES.get());
        EvidenceBudget::for_lean(
            limits.max_wall_time,
            limits.max_memory,
            limits.max_output,
            cancel,
        )
    } else {
        EvidenceBudget::new(limits.max_wall_time, limits.max_memory, limits.max_output)
            .with_cancel(cancel)
    };
    let mut versions = Map::new();
    // Keep the recorded strings in one map until a terminal outcome owns it.
    let pending_versions = Value::Null;
    macro_rules! attach_versions {
        ($result:expr) => {
            $result.map(|result: outcome::EvidenceOutcome| result.with_tool_versions(versions))
        };
    }
    macro_rules! poll_proof {
        () => {
            if let Some(proof) = budget.proof() {
                if let Err(stop) = proof.poll() {
                    return attach_versions!(outcome::proof_stop(
                        member,
                        assembled,
                        proof,
                        stop,
                        limits,
                        &pending_versions,
                        mapper_version,
                    ));
                }
            }
        };
    }
    let _rendered_storage = if let Some(proof) = budget.proof() {
        let rendered = assembled.export["target_text"].as_str().unwrap_or_default();
        match proof.retain(u64::try_from(rendered.len()).unwrap_or(u64::MAX)) {
            Ok(lease) => Some(lease),
            Err(stop) => {
                return attach_versions!(outcome::proof_stop(
                    member,
                    assembled,
                    proof,
                    stop,
                    limits,
                    &pending_versions,
                    mapper_version,
                ));
            }
        }
    } else {
        None
    };
    poll_proof!();
    let sandbox = Sandbox::new();
    poll_proof!();
    let sandbox = match sandbox {
        Ok(sandbox) => sandbox,
        Err(error) => {
            return attach_versions!(Ok(outcome::unavailable(
                member,
                assembled,
                "sandbox",
                &format!("cannot create private run directory: {error}"),
                &pending_versions,
                mapper_version,
            )));
        }
    };
    let probed = tools::probe_with_budget(selected, host, &sandbox, &mut budget);
    poll_proof!();
    let mut probed = match probed {
        Ok(probed) => probed,
        Err(unavailable) => {
            if let Some(cause) = unavailable.cancelled {
                return Err(SettlementError::Cancelled(cause));
            }
            return attach_versions!(Ok(outcome::probe_failure(
                member,
                assembled,
                &unavailable,
                limits,
                &pending_versions,
                mapper_version,
            )));
        }
    };
    let selected_version = if selected == Tool::Lean {
        probed.take_version()
    } else {
        probed.version().to_owned()
    };
    versions.insert(tool_name.to_owned(), Value::String(selected_version));
    let mut lean_host = None;
    let mut checker_probed = None;
    let mut inspector_probed = None;
    let mut sandbox_probed = None;
    if selected == Tool::Lean {
        poll_proof!();
        let sandbox_tool = tools::probe_with_budget(Tool::Bubblewrap, host, &sandbox, &mut budget);
        poll_proof!();
        let mut sandbox_tool = match sandbox_tool {
            Ok(tool) => tool,
            Err(unavailable) => {
                if let Some(cause) = unavailable.cancelled {
                    return Err(SettlementError::Cancelled(cause));
                }
                return attach_versions!(Ok(outcome::probe_failure(
                    member,
                    assembled,
                    &unavailable,
                    limits,
                    &pending_versions,
                    mapper_version,
                )));
            }
        };
        versions.insert(
            "sandbox".to_owned(),
            Value::String(sandbox_tool.take_version()),
        );
        poll_proof!();
        let resolve = tools::bundled_lean(&probed, host);
        poll_proof!();
        let (resolved_host, checker) = match resolve {
            Ok(selection) => selection,
            Err(unavailable) => {
                return attach_versions!(Ok(outcome::probe_failure(
                    member,
                    assembled,
                    &unavailable,
                    limits,
                    &pending_versions,
                    mapper_version,
                )));
            }
        };
        let inspector = tools::first_party_inspector(&resolved_host);
        poll_proof!();
        let inspector = match inspector {
            Ok(inspector) => inspector,
            Err(unavailable) => {
                return attach_versions!(Ok(outcome::probe_failure(
                    member,
                    assembled,
                    &unavailable,
                    limits,
                    &pending_versions,
                    mapper_version,
                )));
            }
        };
        let version = versions["lean"]
            .as_str()
            .expect("the Lean compiler reported its release");
        let bundled_version = budget.retain_reported_version(version);
        poll_proof!();
        versions.insert(
            "leanchecker".to_owned(),
            Value::String(bundled_version.expect("a version allocation stop was settled")),
        );
        let probe_dir = sandbox.path().join("probe");
        let made_probe_dir = std::fs::create_dir(&probe_dir);
        poll_proof!();
        made_probe_dir.map_err(|error| SettlementError::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: format!("cannot create the sandbox probe directory: {error}"),
        })?;
        let search = resolved_host.lean_search_path();
        let environment = resolved_host.lean_environment(&search);
        let version_args = [OsString::from("--version")];
        let inspector_args = [
            OsString::from(super::lean::INSPECTOR_FLAG),
            OsString::from("--version"),
        ];
        for (runtime, label, args) in [
            (&probed, "lean", version_args.as_slice()),
            (&inspector, "fsl-inspector", inspector_args.as_slice()),
        ] {
            match tools::run_sandboxed(
                SandboxInvocation::new(
                    &sandbox_tool,
                    runtime,
                    args,
                    sandbox.path(),
                    &probe_dir,
                    &resolved_host,
                    &environment,
                ),
                &mut budget,
            ) {
                SandboxRun::Run(tools::RunEnd::Exited {
                    code: Some(0),
                    stdout,
                    stderr,
                }) if if label == "lean" {
                    tools::probe_output_matches(
                        &stdout,
                        &stderr,
                        versions["lean"].as_str().unwrap(),
                    )
                } else {
                    stdout == super::lean::INSPECTOR_VERSION && stderr.is_empty()
                } => {}
                SandboxRun::Run(end) => {
                    let (setting, ceiling) = match end {
                        tools::RunEnd::Cancelled(cause) => {
                            return Err(SettlementError::Cancelled(cause))
                        }
                        tools::RunEnd::WallExceeded => {
                            ("export_evidence.max_wall_time", limits.max_wall_time)
                        }
                        tools::RunEnd::MemoryExceeded => {
                            ("export_evidence.max_memory", limits.max_memory)
                        }
                        tools::RunEnd::OutputExceeded => {
                            ("export_evidence.max_output", limits.max_output)
                        }
                        tools::RunEnd::Exited { code, .. } => {
                            let reason = if code == Some(0) {
                                format!("sandboxed {label} reported an incompatible identity")
                            } else {
                                format!("sandboxed {label} version probe exited {code:?}")
                            };
                            return attach_versions!(Ok(outcome::unavailable(
                                member,
                                assembled,
                                if label == "lean" { "sandbox" } else { label },
                                &reason,
                                &pending_versions,
                                mapper_version,
                            )));
                        }
                    };
                    return attach_versions!(Ok(outcome::incomplete(
                        member,
                        assembled,
                        setting,
                        ceiling,
                        &pending_versions,
                        mapper_version,
                    )));
                }
                SandboxRun::Unavailable(reason) => {
                    return attach_versions!(Ok(outcome::unavailable(
                        member,
                        assembled,
                        "sandbox",
                        &reason,
                        &pending_versions,
                        mapper_version,
                    )));
                }
            }
        }
        lean_host = Some(resolved_host);
        checker_probed = Some(checker);
        inspector_probed = Some(inspector);
        sandbox_probed = Some(sandbox_tool);
    } else if selected == Tool::Tlc {
        if let Err(unavailable) = tools::probe_tlc_json_trace(&probed, &sandbox, &mut budget) {
            if let Some(cause) = unavailable.cancelled {
                return Err(SettlementError::Cancelled(cause));
            }
            return attach_versions!(Ok(outcome::probe_failure(
                member,
                assembled,
                &unavailable,
                limits,
                &pending_versions,
                mapper_version,
            )));
        }
    }
    poll_proof!();
    let inputs = read_artifact_inputs(directory, body, limits.max_artifact, cancel, budget.proof());
    poll_proof!();
    let inputs = inputs?;
    if let Some(cause) = cancel.cause() {
        return Err(SettlementError::Cancelled(cause));
    }
    let context = settle::SettleContext::new(
        member,
        assembled,
        &inputs.bytes,
        &probed,
        &sandbox,
        &mut budget,
        &pending_versions,
        limits,
        mapper_version,
        checker_probed.as_ref(),
        inspector_probed.as_ref(),
        sandbox_probed.as_ref(),
        lean_host.as_ref().unwrap_or(host),
    );
    let result = match selected {
        Tool::Tlc => settle::settle_tlc(context),
        Tool::Lean => settle::settle_lean(context),
        Tool::Bubblewrap => Err(SettlementError::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: "an internal helper tool cannot settle evidence".to_owned(),
        }),
    };
    attach_versions!(result)
}

struct ArtifactInputs {
    bytes: BTreeMap<String, Vec<u8>>,
    _retained: Vec<StorageLease>,
}

fn read_artifact_inputs(
    directory: &Path,
    body: &Map<String, Value>,
    maximum: u64,
    cancel: &filament_exact::Cancel,
    proof: Option<&ProofBudget>,
) -> Result<ArtifactInputs, SettlementError> {
    let mut inputs = BTreeMap::new();
    let mut retained = Vec::new();
    for name in ["artifact", "trace"] {
        if let Some(path) = body.get(name).and_then(Value::as_str) {
            let bytes = match proof {
                Some(proof) => super::artifact::read_with_proof(
                    directory,
                    path,
                    maximum,
                    proof,
                    LeanArtifact::Source,
                )
                .map(|(bytes, lease)| {
                    retained.push(lease);
                    bytes
                }),
                None => super::artifact::read_with_cancel(directory, path, maximum, cancel),
            }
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
    Ok(ArtifactInputs {
        bytes: inputs,
        _retained: retained,
    })
}
