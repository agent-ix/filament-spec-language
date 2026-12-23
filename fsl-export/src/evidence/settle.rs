// SPDX-License-Identifier: AGPL-3.0-or-later
//! Post-admission TLC and Lean evidence settlement for FR-1022.

use super::outcome::EvidenceOutcome;
use super::{artifact, outcome, replay, tlc, Assembled};
use crate::tools::{EvidenceBudget, HostTools, Probed, Sandbox};
use ix_trace_rs::implements;
use serde_json::Value;
use sha2::Digest;
use std::collections::BTreeMap;

/// Input already admitted by the edge for one evidence settlement.
pub struct SettleContext<'a> {
    /// The original evidence request member.
    member: &'a Value,
    /// The export re-derived from the request's source.
    assembled: &'a Assembled,
    /// Admitted artifact and trace bytes keyed by request member.
    input: &'a BTreeMap<String, Vec<u8>>,
    /// Probed backend executable.
    tool: &'a Probed,
    /// Private execution workspace.
    sandbox: &'a Sandbox,
    /// Shared budget across probes and execution.
    budget: &'a mut EvidenceBudget,
    /// Versions of probed tools.
    versions: &'a Value,
    /// The request's effective evidence limits.
    limits: fsl_replay::spine::EvidenceLimits,
    /// The command mapper version written to the stable result document.
    mapper_version: &'a str,
    /// Probed Lean proof checker, when settling Lean evidence.
    checker_tool: Option<&'a Probed>,
    /// Probed namespace sandbox, when settling Lean evidence.
    sandbox_tool: Option<&'a Probed>,
    /// Host tool discovery and environment configuration.
    host: &'a HostTools,
}

impl<'a> SettleContext<'a> {
    /// Build settlement input from the edge's admitted request and host state.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        member: &'a Value,
        assembled: &'a Assembled,
        input: &'a BTreeMap<String, Vec<u8>>,
        tool: &'a Probed,
        sandbox: &'a Sandbox,
        budget: &'a mut EvidenceBudget,
        versions: &'a Value,
        limits: fsl_replay::spine::EvidenceLimits,
        mapper_version: &'a str,
        checker_tool: Option<&'a Probed>,
        sandbox_tool: Option<&'a Probed>,
        host: &'a HostTools,
    ) -> Self {
        Self {
            member,
            assembled,
            input,
            tool,
            sandbox,
            budget,
            versions,
            limits,
            mapper_version,
            checker_tool,
            sandbox_tool,
            host,
        }
    }
}

/// Error produced while settling admitted evidence.
#[derive(Debug, thiserror::Error)]
pub enum SettlementError {
    /// The enclosing route stopped before evidence could settle.
    #[error("route cancelled: {0:?}")]
    Cancelled(filament_exact::CancelCause),
    /// The admitted artifact or trace failed a closed evidence rule.
    #[error("{reason}")]
    ExportRequest {
        /// Request member path relative to `export_evidence`.
        member: String,
        /// Stable request refusal cause.
        cause: &'static str,
        /// Human-readable refusal explanation.
        reason: String,
    },
    /// An internal producer or staging invariant failed.
    #[error("{reason}")]
    ExportMapper {
        /// The producer construct associated with the invariant.
        construct: String,
        /// Human-readable invariant failure.
        reason: String,
    },
    /// Native replay refused an allocation requested by untrusted trace data.
    #[error("native construction refused {requested} bytes")]
    NativeConstruction {
        /// The refused allocator request.
        requested: usize,
        /// Expression location when retained by evaluation.
        location: Option<filament_semantic_value::location::ExpressionLocation>,
    },
}

fn refuse(member: &str, cause: &'static str, reason: impl Into<String>) -> SettlementError {
    SettlementError::ExportRequest {
        member: member.to_owned(),
        cause,
        reason: reason.into(),
    }
}

macro_rules! incomplete {
    ($version:expr; $($arg:expr),* $(,)?) => { outcome::incomplete($($arg,)* $version) };
}
macro_rules! unavailable {
    ($version:expr; $($arg:expr),* $(,)?) => { outcome::unavailable($($arg,)* $version) };
}
macro_rules! failed {
    ($version:expr; $($arg:expr),* $(,)?) => { outcome::failed($($arg,)* $version) };
}
macro_rules! proved {
    ($version:expr; $($arg:expr),* $(,)?) => { outcome::proved($($arg,)* $version) };
}
macro_rules! refuted {
    ($version:expr; $($arg:expr),* $(,)?) => { outcome::refuted($($arg,)* $version) };
}
macro_rules! inconclusive {
    ($version:expr; $($arg:expr),* $(,)?) => { outcome::inconclusive($($arg,)* $version) };
}
macro_rules! proved_with_olean {
    ($version:expr; $($arg:expr),* $(,)?) => { outcome::proved_with_olean($($arg,)* $version) };
}

/// Decode and natively replay a TLC trace against its re-derived export.
///
/// A caller cannot supply the native reproduction decision.
/// ```compile_fail,E0603
/// # use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42")]
/// fn caller_reproduction() {
///     let _ = fsl_export::evidence::settle::settle_reproduction;
/// }
/// ```
#[implements("FR-1022-AC-18", "FR-1022-AC-22")]
#[implements("FR-262-AC-14")]
#[implements("FR-1051-AC-42")]
pub fn settle_trace(
    member: &Value,
    assembled: &Assembled,
    trace: &[u8],
    versions: &Value,
    mapper_version: &str,
) -> std::result::Result<EvidenceOutcome, SettlementError> {
    let text = assembled.export["target_text"].as_str().unwrap_or_default();
    let name_map = assembled.export["name_map"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    match tlc::decode_trace(trace, text, name_map) {
        Ok(decoded) => settle_reproduction(
            member,
            assembled,
            replay::reproduces(
                assembled,
                &decoded,
                member["obligation"].as_str().unwrap_or_default(),
            ),
            &decoded,
            versions,
            mapper_version,
        ),
        Err(error) => Ok(inconclusive!(mapper_version;
            member,
            assembled,
            &format!(
                "TLC trace did not decode through the export name map: {}",
                error.0
            ),
            versions,
        )),
    }
}

/// Settle the original native replay result before rendering semantic evidence.
#[implements("FR-1022-AC-18", "FR-1022-AC-22", "FR-262-AC-14")]
#[implements("FR-1051-AC-42")]
fn settle_reproduction(
    member: &Value,
    assembled: &Assembled,
    reproduction: std::result::Result<
        std::result::Result<(), replay::ReplayMismatch>,
        fsl_eval::simulation::ExpansionFailure,
    >,
    decoded: &tlc::Trace,
    versions: &Value,
    mapper_version: &str,
) -> std::result::Result<EvidenceOutcome, SettlementError> {
    let Some(reason) = replay_disagreement(reproduction)? else {
        return Ok(refuted!(mapper_version; member, assembled, versions));
    };
    Ok(inconclusive!(mapper_version;
        member,
        assembled,
        &format!(
            "TLC trace with {} states and {} actions did not replay natively: {reason}",
            decoded.states.len(),
            decoded.actions.len()
        ),
        versions,
    ))
}

/// Keep physical allocation denial distinct from a semantic disagreement.
#[implements("FR-262-AC-14")]
fn replay_disagreement(
    reproduction: std::result::Result<
        std::result::Result<(), replay::ReplayMismatch>,
        fsl_eval::simulation::ExpansionFailure,
    >,
) -> std::result::Result<Option<replay::ReplayMismatch>, SettlementError> {
    Ok(match reproduction {
        Ok(Ok(())) => None,
        Ok(Err(reason)) => Some(reason),
        Err(stop) => {
            if let Some(requested) = stop.allocation_requested() {
                return Err(SettlementError::NativeConstruction {
                    requested,
                    location: None,
                });
            }
            Some(replay::ReplayMismatch::ExpansionRefused)
        }
    })
}

/// Settle one TLC run against its admitted configuration and trace.
#[implements(
    "FR-1022-AC-16",
    "FR-1022-AC-17",
    "FR-1022-AC-19",
    "FR-1022-AC-20",
    "FR-1022-AC-22"
)]
pub fn settle_tlc(
    context: SettleContext<'_>,
) -> std::result::Result<EvidenceOutcome, SettlementError> {
    let SettleContext {
        member,
        assembled,
        input,
        tool,
        sandbox,
        budget,
        versions,
        limits,
        mapper_version,
        host: _,
        checker_tool: _,
        sandbox_tool: _,
    } = context;
    let artifact = input.get("artifact").cloned().ok_or_else(|| {
        refuse(
            "/artifact",
            "invalid-value",
            "configuration was not admitted",
        )
    })?;
    let parsed = tlc::Config::parse(&artifact)
        .map_err(|error| refuse("/artifact", "invalid-value", error.0))?;
    let obligation = member["obligation"].as_str().unwrap_or_default();
    let check = crate::mangle("c_", obligation);
    let (config, bounded) = parsed
        .regenerate(&check)
        .map_err(|error| refuse("/artifact", "invalid-value", error.0))?;
    let target_text = assembled.export["target_text"].as_str().unwrap_or_default();
    let module = target_text
        .lines()
        .next()
        .and_then(|line| line.strip_prefix("---- MODULE "))
        .and_then(|line| line.strip_suffix(" ----"))
        .filter(|name| {
            !name.is_empty()
                && name
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        })
        .ok_or_else(|| SettlementError::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: "the re-derived TLA+ module has no safe module identity".to_owned(),
        })?;
    std::fs::write(sandbox.path().join(format!("{module}.tla")), target_text).map_err(|error| {
        refuse(
            "/artifact",
            "invalid-value",
            format!("cannot stage mapped module: {error}"),
        )
    })?;
    std::fs::write(sandbox.path().join(format!("{module}.cfg")), config).map_err(|error| {
        refuse(
            "/artifact",
            "invalid-value",
            format!("cannot stage regenerated configuration: {error}"),
        )
    })?;
    let args = [
        std::ffi::OsString::from("-workers"),
        std::ffi::OsString::from("1"),
        std::ffi::OsString::from("-dumpTrace"),
        std::ffi::OsString::from("json"),
        std::ffi::OsString::from("counterexample.json"),
        std::ffi::OsString::from("-config"),
        std::ffi::OsString::from(format!("{module}.cfg")),
        std::ffi::OsString::from(format!("{module}.tla")),
    ];
    match budget.run(tool, &args, sandbox) {
        crate::tools::RunEnd::Cancelled(cause) => Err(SettlementError::Cancelled(cause)),
        crate::tools::RunEnd::WallExceeded => Ok(incomplete!(mapper_version;
            member,
            assembled,
            "export_evidence.max_wall_time",
            limits.max_wall_time,
            versions,
        )),
        crate::tools::RunEnd::MemoryExceeded => Ok(incomplete!(mapper_version;
            member,
            assembled,
            "export_evidence.max_memory",
            limits.max_memory,
            versions,
        )),
        crate::tools::RunEnd::OutputExceeded => Ok(incomplete!(mapper_version;
            member,
            assembled,
            "export_evidence.max_output",
            limits.max_output,
            versions,
        )),
        crate::tools::RunEnd::Exited {
            code: Some(0),
            stdout,
            stderr,
        } => {
            let report = format!(
                "{}\n{}",
                String::from_utf8_lossy(&stdout),
                String::from_utf8_lossy(&stderr)
            );
            if report.contains("Error:") || crate::tools::tlc_distinct_states(&report).is_none() {
                Ok(failed!(mapper_version;
                    member,
                    assembled,
                    "tlc",
                    "TLC returned an error after its version probe",
                    versions,
                ))
            } else {
                Ok(proved!(mapper_version; member, assembled, &bounded, versions))
            }
        }
        crate::tools::RunEnd::Exited {
            code: Some(code),
            stdout,
            stderr,
        } => {
            let report = format!(
                "{}\n{}",
                String::from_utf8_lossy(&stdout),
                String::from_utf8_lossy(&stderr)
            );
            if report.contains(" is violated.") {
                let trace = match input.get("trace").cloned() {
                    Some(trace) => Some(trace),
                    None => match artifact::read_with_cancel(
                        sandbox.path(),
                        "counterexample.json",
                        limits.max_artifact,
                        &assembled.replay().cancel,
                    ) {
                        Ok(trace) => Some(trace),
                        Err(error) if error.limit_reached() => {
                            return Ok(incomplete!(mapper_version;
                                member,
                                assembled,
                                "export_evidence.max_artifact",
                                limits.max_artifact,
                                versions,
                            ));
                        }
                        Err(error) => {
                            if let Some(cause) = error.cancelled() {
                                return Err(SettlementError::Cancelled(cause));
                            }
                            None
                        }
                    },
                };
                match trace {
                    Some(trace) => {
                        settle_trace(member, assembled, &trace, versions, mapper_version)
                    }
                    None => Ok(inconclusive!(mapper_version;
                        member,
                        assembled,
                        "TLC reported a violation but produced no admitted JSON trace",
                        versions,
                    )),
                }
            } else {
                Ok(failed!(mapper_version;
                    member,
                    assembled,
                    "tlc",
                    &format!("TLC exited {code}"),
                    versions,
                ))
            }
        }
        crate::tools::RunEnd::Exited { code: None, .. } => Ok(failed!(mapper_version;
            member,
            assembled,
            "tlc",
            "TLC could not be started after its version probe",
            versions,
        )),
    }
}

#[implements(
    "FR-1022-AC-1",
    "FR-1022-AC-10",
    "FR-1022-AC-11",
    "FR-1022-AC-12",
    "FR-1022-AC-13",
    "FR-1022-AC-14",
    "FR-1022-AC-19",
    "FR-1022-AC-20",
    "FR-1022-AC-22"
)]
/// Compile and validate an admitted Lean proof artifact against its re-derived export.
pub fn settle_lean(
    context: SettleContext<'_>,
) -> std::result::Result<EvidenceOutcome, SettlementError> {
    let SettleContext {
        member,
        assembled,
        input,
        tool,
        sandbox,
        budget,
        versions,
        limits,
        mapper_version,
        checker_tool,
        sandbox_tool,
        host,
    } = context;
    let Some(checker_tool) = checker_tool else {
        return Err(SettlementError::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: "the admitted Lean route has no probed lean4checker".to_owned(),
        });
    };
    let Some(sandbox_tool) = sandbox_tool else {
        return Ok(unavailable!(mapper_version;
            member,
            assembled,
            "sandbox",
            "the admitted Lean route has no probed namespace sandbox",
            versions,
        ));
    };
    let (proof, module) = lean_proof_context(assembled, input)?;
    let proof_name = crate::mangle("Pf_", member["obligation"].as_str().unwrap_or_default());
    let target_name = crate::mangle("Ob_", member["obligation"].as_str().unwrap_or_default());
    let base = sandbox.path();
    let phase0 = base.join("phase0");
    let compile = base.join("compile");
    let checker = base.join("checker");
    for directory in [&phase0, &compile, &checker] {
        std::fs::create_dir_all(directory).map_err(|error| SettlementError::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: format!("cannot create private Lean phase directory: {error}"),
        })?;
    }
    let target_source = phase0.join(format!("{module}.lean"));
    std::fs::write(
        &target_source,
        assembled.export["target_text"].as_str().unwrap_or_default(),
    )
    .map_err(|error| SettlementError::ExportMapper {
        construct: "export_evidence".to_owned(),
        reason: format!("cannot stage the re-derived Lean module: {error}"),
    })?;
    let mut lean_path = vec![phase0.clone(), checker.clone()];
    lean_path.extend(host.lean_search_path());
    lean_path.sort();
    lean_path.dedup();
    let env = host.lean_environment(&lean_path);
    let target_olean = phase0.join(format!("{module}.olean"));
    let compile_args = [
        std::ffi::OsString::from("-o"),
        target_olean.as_os_str().to_owned(),
        target_source.as_os_str().to_owned(),
    ];
    match crate::tools::run_sandboxed(
        crate::tools::SandboxInvocation::new(
            sandbox_tool,
            tool,
            &compile_args,
            base,
            &phase0,
            host,
            &env,
        ),
        budget,
    ) {
        crate::tools::SandboxRun::Unavailable(reason) => {
            return Ok(unavailable!(mapper_version;
                member, assembled, "sandbox", &reason, versions,
            ))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::Cancelled(cause)) => {
            return Err(SettlementError::Cancelled(cause))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::WallExceeded) => {
            return Ok(incomplete!(mapper_version;
                member,
                assembled,
                "export_evidence.max_wall_time",
                limits.max_wall_time,
                versions,
            ))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::MemoryExceeded) => {
            return Ok(incomplete!(mapper_version;
                member,
                assembled,
                "export_evidence.max_memory",
                limits.max_memory,
                versions,
            ))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::OutputExceeded) => {
            return Ok(incomplete!(mapper_version;
                member,
                assembled,
                "export_evidence.max_output",
                limits.max_output,
                versions,
            ))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::Exited { code: Some(0), .. }) => {}
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::Exited { code, .. }) => {
            return Ok(failed!(mapper_version;
                member,
                assembled,
                "lean",
                &format!("Lean failed to compile the re-derived module (exit {code:?})"),
                versions,
            ));
        }
    }
    let compile_source = compile.join("FslArtifact.lean");
    std::fs::write(&compile_source, proof).map_err(|error| {
        refuse(
            "/artifact",
            "invalid-value",
            format!("cannot stage proof source: {error}"),
        )
    })?;
    let proof_olean = compile.join("FslArtifact.olean");
    let args = [
        std::ffi::OsString::from("-o"),
        proof_olean.as_os_str().to_owned(),
        compile_source.as_os_str().to_owned(),
    ];
    match crate::tools::run_sandboxed(
        crate::tools::SandboxInvocation::new(sandbox_tool, tool, &args, base, &compile, host, &env),
        budget,
    ) {
        crate::tools::SandboxRun::Unavailable(reason) => {
            return Ok(unavailable!(mapper_version;
                member, assembled, "sandbox", &reason, versions,
            ))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::Cancelled(cause)) => {
            return Err(SettlementError::Cancelled(cause))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::WallExceeded) => {
            return Ok(incomplete!(mapper_version;
                member,
                assembled,
                "export_evidence.max_wall_time",
                limits.max_wall_time,
                versions,
            ))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::MemoryExceeded) => {
            return Ok(incomplete!(mapper_version;
                member,
                assembled,
                "export_evidence.max_memory",
                limits.max_memory,
                versions,
            ))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::OutputExceeded) => {
            return Ok(incomplete!(mapper_version;
                member,
                assembled,
                "export_evidence.max_output",
                limits.max_output,
                versions,
            ))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::Exited { code: Some(0), .. }) => {}
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::Exited { .. }) => {
            return Err(refuse(
                "/artifact",
                "invalid-value",
                "Lean could not compile the proof artifact",
            ));
        }
    }
    let admitted = artifact::read_with_cancel(
        base,
        "compile/FslArtifact.olean",
        limits.max_artifact,
        &assembled.replay().cancel,
    )
    .map_err(|error| match error.cancelled() {
        Some(cause) => SettlementError::Cancelled(cause),
        None => refuse("/artifact", "invalid-value", error.to_string()),
    })?;
    let owned_olean = checker.join("FslArtifact.olean");
    std::fs::write(&owned_olean, &admitted).map_err(|error| SettlementError::ExportMapper {
        construct: "export_evidence".to_owned(),
        reason: format!("cannot retain admitted proof olean: {error}"),
    })?;
    match crate::evidence::check_lean_artifact(
        &lean_path,
        &owned_olean,
        &module,
        &target_name,
        &proof_name,
    ) {
        Ok(()) => {}
        Err(crate::evidence::StructuralFault::Artifact(reason)) => {
            return Err(refuse("/artifact", "invalid-value", reason));
        }
        Err(crate::evidence::StructuralFault::Mapper(reason)) => {
            return Ok(failed!(mapper_version; member, assembled, "lean", &reason, versions));
        }
    }
    let replay_args = [std::ffi::OsString::from("FslArtifact")];
    match crate::tools::run_sandboxed(
        crate::tools::SandboxInvocation::new(
            sandbox_tool,
            checker_tool,
            &replay_args,
            base,
            &checker,
            host,
            &env,
        ),
        budget,
    ) {
        crate::tools::SandboxRun::Unavailable(reason) => Ok(unavailable!(mapper_version;
            member, assembled, "sandbox", &reason, versions,
        )),
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::Cancelled(cause)) => {
            Err(SettlementError::Cancelled(cause))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::WallExceeded) => {
            Ok(incomplete!(mapper_version;
                member,
                assembled,
                "export_evidence.max_wall_time",
                limits.max_wall_time,
                versions,
            ))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::MemoryExceeded) => {
            Ok(incomplete!(mapper_version;
                member,
                assembled,
                "export_evidence.max_memory",
                limits.max_memory,
                versions,
            ))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::OutputExceeded) => {
            Ok(incomplete!(mapper_version;
                member,
                assembled,
                "export_evidence.max_output",
                limits.max_output,
                versions,
            ))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::Exited { code: Some(0), .. }) => {
            let digest = sha2::Sha256::digest(&admitted);
            let digest = digest
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect::<String>();
            Ok(proved_with_olean!(mapper_version; member, assembled, versions, &digest,))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::Exited { code: None, .. }) => {
            Ok(failed!(mapper_version;
                member,
                assembled,
                "lean4checker",
                "checker vanished after its passing probe",
                versions,
            ))
        }
        crate::tools::SandboxRun::Run(crate::tools::RunEnd::Exited { .. }) => Err(refuse(
            "/artifact",
            "invalid-value",
            "lean4checker rejected the admitted proof olean",
        )),
    }
}

#[implements("FR-1022-AC-16", "FR-1022-AC-17", "FR-1022-AC-19")]
fn lean_proof_context<'a>(
    assembled: &Assembled,
    input: &'a std::collections::BTreeMap<String, Vec<u8>>,
) -> std::result::Result<(&'a [u8], String), SettlementError> {
    let proof = input.get("artifact").ok_or_else(|| {
        refuse(
            "/artifact",
            "invalid-value",
            "proof source was not admitted",
        )
    })?;
    let module = assembled.export["target_text"]
        .as_str()
        .and_then(|text| text.lines().next())
        .and_then(|line| line.strip_prefix("namespace "))
        .ok_or_else(|| SettlementError::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: "the re-derived Lean module has no safe module identity".to_owned(),
        })?;
    let module = module.split_whitespace().next().unwrap_or_default();
    if module.is_empty()
        || !module
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
    {
        return Err(SettlementError::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: "the re-derived Lean module has no safe module identity".to_owned(),
        });
    }
    Ok((proof, module.to_owned()))
}

#[cfg(test)]
mod native_allocation_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-262-AC-14", "FR-1051-AC-42")]
    fn native_export_replay_allocation_is_not_a_disagreement() {
        let error = replay_disagreement(Err(fsl_eval::simulation::ExpansionFailure::allocation(
            9191,
        )))
        .expect_err("physical failure precedes inconclusive evidence");
        assert!(matches!(
            error,
            SettlementError::NativeConstruction {
                requested: 9191,
                location: None
            }
        ));
    }
}
