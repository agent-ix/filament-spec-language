// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1022: admission, binding, and settlement of export evidence.

mod binding;
mod result;

use super::super::{CommandRunLimits, RequestOverrides, Result, RunCause, RunResult};
use fsl_export::evidence::{artifact, replay, tlc, Assembled};
use ix_trace_rs::implements;
use serde_json::Value;
use sha2::Digest;
use std::path::Path;

/// Every member of `export_evidence`; `trace` and `export` are optional.
const MEMBERS: [&str; 6] = [
    "package",
    "obligation",
    "tool",
    "artifact",
    "trace",
    "export",
];

struct SettleContext<'a> {
    member: &'a Value,
    assembled: &'a Assembled,
    input: &'a std::collections::BTreeMap<String, Vec<u8>>,
    tool: &'a fsl_export::tools::Probed,
    sandbox: &'a fsl_export::tools::Sandbox,
    budget: &'a mut fsl_export::tools::EvidenceBudget,
    versions: &'a Value,
    limits: fsl_replay::spine::EvidenceLimits,
}

fn refuse(member: &str, cause: &'static str, reason: impl Into<String>) -> RunCause {
    RunCause::ExportRequest {
        path: format!("/export_evidence{member}"),
        cause,
        reason: reason.into(),
    }
}

#[implements("FR-1022-AC-3")]
fn package_member(body: &serde_json::Map<String, Value>) -> Result<&Value> {
    let package = body
        .get("package")
        .ok_or_else(|| refuse("/package", "missing-member", "required member is absent"))?;
    if !package.is_object() {
        return Err(refuse("/package", "wrong-value-kind", "expected an object"));
    }
    Ok(package)
}

/// Decode and natively replay a TLC trace before projecting it to a result.
#[implements("FR-1022-AC-18", "FR-1022-AC-22")]
#[implements("FR-262-AC-14")]
fn settle_trace(
    member: &Value,
    assembled: &Assembled,
    trace: &[u8],
    versions: &Value,
) -> Result<RunResult> {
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
        ),
        Err(error) => Ok(result::inconclusive(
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
fn settle_reproduction(
    member: &Value,
    assembled: &Assembled,
    reproduction: std::result::Result<
        std::result::Result<(), replay::ReplayMismatch>,
        fsl_eval::simulation::ExpansionStop,
    >,
    decoded: &tlc::Trace,
    versions: &Value,
) -> Result<RunResult> {
    let reason = match reproduction {
        Ok(Ok(())) => return Ok(result::refuted(member, assembled, versions)),
        Ok(Err(reason)) => reason,
        Err(stop) => {
            if let Some(requested) = stop.allocation_requested {
                return Err(RunCause::NativeConstruction {
                    requested,
                    location: None,
                });
            }
            replay::ReplayMismatch::ExpansionRefused
        }
    };
    Ok(result::inconclusive(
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

/// Validate and bind the evidence input, then admit its files and settle the
/// selected backend's result.
#[ix_trace_rs::string_edge]
#[implements(
    "FR-1022-AC-3",
    "FR-1022-AC-4",
    "FR-1022-AC-6",
    "FR-1022-AC-20",
    "FR-1022-AC-23"
)]
pub(super) fn run(
    directory: &Path,
    bytes: &[u8],
    member: &Value,
    limits: CommandRunLimits,
    overrides: &RequestOverrides<'_>,
) -> Result<RunResult> {
    let host = fsl_export::tools::HostTools::from_env();
    run_with_host(directory, bytes, member, limits, overrides, &host)
}

#[implements(
    "FR-1022-AC-3",
    "FR-1022-AC-4",
    "FR-1022-AC-6",
    "FR-1022-AC-20",
    "FR-1022-AC-23"
)]
fn run_with_host(
    directory: &Path,
    bytes: &[u8],
    member: &Value,
    limits: CommandRunLimits,
    overrides: &RequestOverrides<'_>,
    host: &fsl_export::tools::HostTools,
) -> Result<RunResult> {
    let body = member
        .as_object()
        .ok_or_else(|| refuse("", "wrong-value-kind", "expected an object"))?;
    if let Some(name) = body.keys().find(|name| !MEMBERS.contains(&name.as_str())) {
        return Err(refuse(
            &format!("/{name}"),
            "unknown-member",
            "unknown evidence member",
        ));
    }
    package_member(body)?;
    for name in ["obligation", "tool", "artifact"] {
        let path = format!("/{name}");
        let value = body
            .get(name)
            .ok_or_else(|| refuse(&path, "missing-member", "required member is absent"))?;
        let text = value
            .as_str()
            .ok_or_else(|| refuse(&path, "wrong-value-kind", "expected a string"))?;
        if text.is_empty() {
            return Err(refuse(&path, "invalid-value", "must not be empty"));
        }
        if name == "tool" && !["tlc", "apalache", "tlaps", "lean"].contains(&text) {
            return Err(refuse(
                &path,
                "invalid-value",
                "expected tlc, apalache, tlaps or lean",
            ));
        }
    }
    if let Some(trace) = body.get("trace") {
        let text = trace
            .as_str()
            .ok_or_else(|| refuse("/trace", "wrong-value-kind", "expected a string"))?;
        if text.is_empty() {
            return Err(refuse("/trace", "invalid-value", "must not be empty"));
        }
        if !matches!(body["tool"].as_str(), Some("tlc" | "apalache")) {
            return Err(refuse(
                "/trace",
                "invalid-value",
                "a trace is read for tlc and apalache only",
            ));
        }
    }
    if body.get("export").is_some_and(|export| !export.is_object()) {
        return Err(refuse("/export", "wrong-value-kind", "expected an object"));
    }
    let request: super::super::wire::Request = super::super::request(bytes)?;
    super::super::refuse_transfer_selection_conflict(&request)?;
    for (name, present) in super::super::TRANSFER_EXCLUSIVE {
        if name != "export_evidence" && name != "package" && present(&request) {
            return Err(RunCause::ClauseRequest {
                member: "export_evidence".to_owned(),
                reason: format!("export_evidence is exclusive with {name}"),
            });
        }
    }
    super::super::overrides::admit(super::super::overrides::RunRoute::ExportEvidence, overrides)?;
    let assembled = match binding::bind(directory, bytes, body, limits, overrides)? {
        binding::Binding::Unchanged(result) => return Ok(*result),
        binding::Binding::Bound(assembled) => *assembled,
    };
    let tool_name = body["tool"].as_str().unwrap_or_default();
    if matches!(tool_name, "apalache" | "tlaps") {
        return Ok(result::unsupported_projection(
            member, &assembled, tool_name,
        ));
    }
    let evidence_limits = overrides.spine_limits().evidence;
    let mut budget = fsl_export::tools::EvidenceBudget::new(
        evidence_limits.max_wall_time,
        evidence_limits.max_memory,
        evidence_limits.max_output,
    );
    let sandbox = match fsl_export::tools::Sandbox::new() {
        Ok(sandbox) => sandbox,
        Err(error) => {
            return Ok(result::unavailable(
                member,
                &assembled,
                "sandbox",
                &format!("cannot create private run directory: {error}"),
                &serde_json::json!({}),
            ));
        }
    };
    let selected = match tool_name {
        "tlc" => fsl_export::tools::Tool::Tlc,
        "lean" => fsl_export::tools::Tool::Lean,
        _ => unreachable!("the request shape admitted a known tool"),
    };
    let probed = match fsl_export::tools::probe_with_budget(selected, host, &sandbox, &mut budget) {
        Ok(probed) => probed,
        Err(unavailable) => {
            return Ok(result::probe_failure(
                member,
                &assembled,
                &unavailable,
                evidence_limits,
                &serde_json::json!({}),
            ));
        }
    };
    let mut versions = serde_json::Map::new();
    versions.insert(tool_name.to_owned(), Value::String(probed.version.clone()));
    let mut checker_probed = None;
    let mut sandbox_probed = None;
    if selected == fsl_export::tools::Tool::Lean {
        let checker = match fsl_export::tools::probe_with_budget(
            fsl_export::tools::Tool::Lean4Checker,
            host,
            &sandbox,
            &mut budget,
        ) {
            Ok(checker) if checker.version == probed.version => checker,
            Ok(checker) => {
                return Ok(result::unavailable(
                    member,
                    &assembled,
                    "lean4checker",
                    &format!(
                        "checker release {:?} differs from Lean release {:?}",
                        checker.version, probed.version
                    ),
                    &Value::Object(versions),
                ));
            }
            Err(unavailable) => {
                return Ok(result::probe_failure(
                    member,
                    &assembled,
                    &unavailable,
                    evidence_limits,
                    &Value::Object(versions),
                ));
            }
        };
        checker_probed = Some(checker.clone());
        versions.insert(
            "lean4checker".to_owned(),
            Value::String(checker.version.clone()),
        );
        let sandbox_tool = match fsl_export::tools::probe_with_budget(
            fsl_export::tools::Tool::Bubblewrap,
            host,
            &sandbox,
            &mut budget,
        ) {
            Ok(tool) => tool,
            Err(unavailable) => {
                return Ok(result::probe_failure(
                    member,
                    &assembled,
                    &unavailable,
                    evidence_limits,
                    &Value::Object(versions),
                ));
            }
        };
        sandbox_probed = Some(sandbox_tool.clone());
        versions.insert(
            "sandbox".to_owned(),
            Value::String(sandbox_tool.version.clone()),
        );
        let probe_dir = sandbox.path().join("probe");
        std::fs::create_dir(&probe_dir).map_err(|error| RunCause::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: format!("cannot create the sandbox probe directory: {error}"),
        })?;
        let search = host.lean_search_path();
        let environment = host.lean_environment(&search);
        let version_args = [std::ffi::OsString::from("--version")];
        for (runtime, expected, label) in [
            (&probed, probed.version.as_str(), "lean"),
            (&checker, checker.version.as_str(), "lean4checker"),
        ] {
            match fsl_export::tools::run_sandboxed(
                fsl_export::tools::SandboxInvocation {
                    bubblewrap: &sandbox_tool,
                    tool: runtime,
                    args: &version_args,
                    workspace: sandbox.path(),
                    writable: &probe_dir,
                    host,
                    environment: &environment,
                },
                &mut budget,
            ) {
                fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::Exited {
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
                fsl_export::tools::SandboxRun::Run(end) => {
                    let reason = match end {
                        fsl_export::tools::RunEnd::WallExceeded => {
                            "sandboxed version probe exceeded the shared deadline".to_owned()
                        }
                        fsl_export::tools::RunEnd::MemoryExceeded => {
                            "sandboxed version probe exceeded the process-group RSS cap".to_owned()
                        }
                        fsl_export::tools::RunEnd::OutputExceeded => {
                            "sandboxed version probe exceeded the aggregate output cap".to_owned()
                        }
                        fsl_export::tools::RunEnd::Exited {
                            code,
                            stdout,
                            stderr,
                        } => format!(
                            "sandboxed {label} version probe exited {code:?}: {}{}",
                            String::from_utf8_lossy(&stdout),
                            String::from_utf8_lossy(&stderr)
                        ),
                    };
                    return Ok(result::unavailable(
                        member,
                        &assembled,
                        "sandbox",
                        &reason,
                        &Value::Object(versions),
                    ));
                }
                fsl_export::tools::SandboxRun::Unavailable(reason) => {
                    return Ok(result::unavailable(
                        member,
                        &assembled,
                        "sandbox",
                        &reason,
                        &Value::Object(versions),
                    ));
                }
            }
        }
    } else if selected == fsl_export::tools::Tool::Tlc {
        if let Err(unavailable) =
            fsl_export::tools::probe_tlc_json_trace(&probed, &sandbox, &mut budget)
        {
            return Ok(result::probe_failure(
                member,
                &assembled,
                &unavailable,
                evidence_limits,
                &Value::Object(versions),
            ));
        }
    }
    let versions = Value::Object(versions);
    let maximum = overrides.spine_limits().evidence.max_artifact;
    let mut inputs = std::collections::BTreeMap::new();
    for name in ["artifact", "trace"] {
        if let Some(path) = body.get(name).and_then(Value::as_str) {
            let bytes = artifact::read(directory, path, maximum)
                .map_err(|error| refuse(&format!("/{name}"), "invalid-value", error.to_string()))?;
            inputs.insert(name.to_owned(), bytes);
        }
    }
    match selected {
        fsl_export::tools::Tool::Tlc => settle_tlc(SettleContext {
            member,
            assembled: &assembled,
            input: &inputs,
            tool: &probed,
            sandbox: &sandbox,
            budget: &mut budget,
            versions: &versions,
            limits: evidence_limits,
        }),
        fsl_export::tools::Tool::Lean => settle_lean(
            SettleContext {
                member,
                assembled: &assembled,
                input: &inputs,
                tool: &probed,
                sandbox: &sandbox,
                budget: &mut budget,
                versions: &versions,
                limits: evidence_limits,
            },
            checker_probed.as_ref(),
            sandbox_probed.as_ref(),
            host,
        ),
        fsl_export::tools::Tool::Lean4Checker | fsl_export::tools::Tool::Bubblewrap => {
            unreachable!("only selected evidence backends are settled")
        }
    }
}

#[implements(
    "FR-1022-AC-16",
    "FR-1022-AC-17",
    "FR-1022-AC-19",
    "FR-1022-AC-20",
    "FR-1022-AC-22"
)]
fn settle_tlc(context: SettleContext<'_>) -> Result<RunResult> {
    let SettleContext {
        member,
        assembled,
        input,
        tool,
        sandbox,
        budget,
        versions,
        limits,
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
    let check = fsl_export::mangle("c_", obligation);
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
        .ok_or_else(|| RunCause::ExportMapper {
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
        fsl_export::tools::RunEnd::WallExceeded => Ok(result::incomplete(
            member,
            assembled,
            "export_evidence.max_wall_time",
            limits.max_wall_time,
            versions,
        )),
        fsl_export::tools::RunEnd::MemoryExceeded => Ok(result::incomplete(
            member,
            assembled,
            "export_evidence.max_memory",
            limits.max_memory,
            versions,
        )),
        fsl_export::tools::RunEnd::OutputExceeded => Ok(result::incomplete(
            member,
            assembled,
            "export_evidence.max_output",
            limits.max_output,
            versions,
        )),
        fsl_export::tools::RunEnd::Exited {
            code: Some(0),
            stdout,
            stderr,
        } => {
            let report = format!(
                "{}\n{}",
                String::from_utf8_lossy(&stdout),
                String::from_utf8_lossy(&stderr)
            );
            if report.contains("Error:")
                || fsl_export::tools::tlc_distinct_states(&report).is_none()
            {
                Ok(result::failed(
                    member,
                    assembled,
                    "tlc",
                    "TLC returned an error after its version probe",
                    versions,
                ))
            } else {
                Ok(result::proved(member, assembled, &bounded, versions))
            }
        }
        fsl_export::tools::RunEnd::Exited {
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
                    None => match artifact::read(
                        sandbox.path(),
                        "counterexample.json",
                        limits.max_artifact,
                    ) {
                        Ok(trace) => Some(trace),
                        Err(artifact::AdmissionError::Limit(_)) => {
                            return Ok(result::incomplete(
                                member,
                                assembled,
                                "export_evidence.max_artifact",
                                limits.max_artifact,
                                versions,
                            ));
                        }
                        Err(_) => None,
                    },
                };
                match trace {
                    Some(trace) => settle_trace(member, assembled, &trace, versions),
                    None => Ok(result::inconclusive(
                        member,
                        assembled,
                        "TLC reported a violation but produced no admitted JSON trace",
                        versions,
                    )),
                }
            } else {
                Ok(result::failed(
                    member,
                    assembled,
                    "tlc",
                    &format!("TLC exited {code}"),
                    versions,
                ))
            }
        }
        fsl_export::tools::RunEnd::Exited { code: None, .. } => Ok(result::failed(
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
fn settle_lean(
    context: SettleContext<'_>,
    checker_tool: Option<&fsl_export::tools::Probed>,
    sandbox_tool: Option<&fsl_export::tools::Probed>,
    host: &fsl_export::tools::HostTools,
) -> Result<RunResult> {
    let SettleContext {
        member,
        assembled,
        input,
        tool,
        sandbox,
        budget,
        versions,
        limits,
    } = context;
    let Some(checker_tool) = checker_tool else {
        return Err(RunCause::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: "the admitted Lean route has no probed lean4checker".to_owned(),
        });
    };
    let Some(sandbox_tool) = sandbox_tool else {
        return Ok(result::unavailable(
            member,
            assembled,
            "sandbox",
            "the admitted Lean route has no probed namespace sandbox",
            versions,
        ));
    };
    let (proof, module) = lean_proof_context(assembled, input)?;
    let proof_name = fsl_export::mangle("Pf_", member["obligation"].as_str().unwrap_or_default());
    let target_name = fsl_export::mangle("Ob_", member["obligation"].as_str().unwrap_or_default());
    let base = sandbox.path();
    let phase0 = base.join("phase0");
    let compile = base.join("compile");
    let checker = base.join("checker");
    for directory in [&phase0, &compile, &checker] {
        std::fs::create_dir_all(directory).map_err(|error| RunCause::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: format!("cannot create private Lean phase directory: {error}"),
        })?;
    }
    let target_source = phase0.join(format!("{module}.lean"));
    std::fs::write(
        &target_source,
        assembled.export["target_text"].as_str().unwrap_or_default(),
    )
    .map_err(|error| RunCause::ExportMapper {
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
    match fsl_export::tools::run_sandboxed(
        fsl_export::tools::SandboxInvocation {
            bubblewrap: sandbox_tool,
            tool,
            args: &compile_args,
            workspace: base,
            writable: &phase0,
            host,
            environment: &env,
        },
        budget,
    ) {
        fsl_export::tools::SandboxRun::Unavailable(reason) => {
            return Ok(result::unavailable(
                member, assembled, "sandbox", &reason, versions,
            ))
        }
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::WallExceeded) => {
            return Ok(result::incomplete(
                member,
                assembled,
                "export_evidence.max_wall_time",
                limits.max_wall_time,
                versions,
            ))
        }
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::MemoryExceeded) => {
            return Ok(result::incomplete(
                member,
                assembled,
                "export_evidence.max_memory",
                limits.max_memory,
                versions,
            ))
        }
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::OutputExceeded) => {
            return Ok(result::incomplete(
                member,
                assembled,
                "export_evidence.max_output",
                limits.max_output,
                versions,
            ))
        }
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::Exited {
            code: Some(0),
            ..
        }) => {}
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::Exited { code, .. }) => {
            return Ok(result::failed(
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
    match fsl_export::tools::run_sandboxed(
        fsl_export::tools::SandboxInvocation {
            bubblewrap: sandbox_tool,
            tool,
            args: &args,
            workspace: base,
            writable: &compile,
            host,
            environment: &env,
        },
        budget,
    ) {
        fsl_export::tools::SandboxRun::Unavailable(reason) => {
            return Ok(result::unavailable(
                member, assembled, "sandbox", &reason, versions,
            ))
        }
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::WallExceeded) => {
            return Ok(result::incomplete(
                member,
                assembled,
                "export_evidence.max_wall_time",
                limits.max_wall_time,
                versions,
            ))
        }
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::MemoryExceeded) => {
            return Ok(result::incomplete(
                member,
                assembled,
                "export_evidence.max_memory",
                limits.max_memory,
                versions,
            ))
        }
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::OutputExceeded) => {
            return Ok(result::incomplete(
                member,
                assembled,
                "export_evidence.max_output",
                limits.max_output,
                versions,
            ))
        }
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::Exited {
            code: Some(0),
            ..
        }) => {}
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::Exited { .. }) => {
            return Err(refuse(
                "/artifact",
                "invalid-value",
                "Lean could not compile the proof artifact",
            ));
        }
    }
    let admitted = artifact::read(base, "compile/FslArtifact.olean", limits.max_artifact)
        .map_err(|error| refuse("/artifact", "invalid-value", error.to_string()))?;
    let owned_olean = checker.join("FslArtifact.olean");
    std::fs::write(&owned_olean, &admitted).map_err(|error| RunCause::ExportMapper {
        construct: "export_evidence".to_owned(),
        reason: format!("cannot retain admitted proof olean: {error}"),
    })?;
    match fsl_export::evidence::check_lean_artifact(
        &lean_path,
        &owned_olean,
        &module,
        &target_name,
        &proof_name,
    ) {
        Ok(()) => {}
        Err(fsl_export::evidence::StructuralFault::Artifact(reason)) => {
            return Err(refuse("/artifact", "invalid-value", reason));
        }
        Err(fsl_export::evidence::StructuralFault::Mapper(reason)) => {
            return Ok(result::failed(member, assembled, "lean", &reason, versions));
        }
    }
    let replay_args = [std::ffi::OsString::from("FslArtifact")];
    match fsl_export::tools::run_sandboxed(
        fsl_export::tools::SandboxInvocation {
            bubblewrap: sandbox_tool,
            tool: checker_tool,
            args: &replay_args,
            workspace: base,
            writable: &checker,
            host,
            environment: &env,
        },
        budget,
    ) {
        fsl_export::tools::SandboxRun::Unavailable(reason) => Ok(result::unavailable(
            member, assembled, "sandbox", &reason, versions,
        )),
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::WallExceeded) => {
            Ok(result::incomplete(
                member,
                assembled,
                "export_evidence.max_wall_time",
                limits.max_wall_time,
                versions,
            ))
        }
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::MemoryExceeded) => {
            Ok(result::incomplete(
                member,
                assembled,
                "export_evidence.max_memory",
                limits.max_memory,
                versions,
            ))
        }
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::OutputExceeded) => {
            Ok(result::incomplete(
                member,
                assembled,
                "export_evidence.max_output",
                limits.max_output,
                versions,
            ))
        }
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::Exited {
            code: Some(0),
            ..
        }) => {
            let digest = sha2::Sha256::digest(&admitted);
            let digest = digest
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect::<String>();
            Ok(result::proved_with_olean(
                member, assembled, versions, &digest,
            ))
        }
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::Exited {
            code: None,
            ..
        }) => Ok(result::failed(
            member,
            assembled,
            "lean4checker",
            "checker vanished after its passing probe",
            versions,
        )),
        fsl_export::tools::SandboxRun::Run(fsl_export::tools::RunEnd::Exited { .. }) => {
            Err(refuse(
                "/artifact",
                "invalid-value",
                "lean4checker rejected the admitted proof olean",
            ))
        }
    }
}

#[implements("FR-1022-AC-16", "FR-1022-AC-17", "FR-1022-AC-19")]
fn lean_proof_context<'a>(
    assembled: &Assembled,
    input: &'a std::collections::BTreeMap<String, Vec<u8>>,
) -> Result<(&'a [u8], String)> {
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
        .ok_or_else(|| RunCause::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: "the re-derived Lean module has no safe module identity".to_owned(),
        })?;
    let module = module.split_whitespace().next().unwrap_or_default();
    if module.is_empty()
        || !module
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
    {
        return Err(RunCause::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: "the re-derived Lean module has no safe module identity".to_owned(),
        });
    }
    Ok((proof, module.to_owned()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::command::ExportSelection;
    use ix_trace_rs::trace;
    use serde_json::json;

    const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile m = \"filament.model.complete/v1\";\n\
         model Queue = \"test/counter\";\n\
         pre SpaceAvailable using v on Queue::Counter::inc { self.value < 2 }\n\
         post AppendOne using v on Queue::Counter::inc \
         { pre(self.value) < 2 and self.value = pre(self.value) + 1 }\n\
         invariant Bounded using m on Queue::Counter at current { self.value <= 2 }\n";
    const MODEL: &[u8] =
        include_bytes!("../../../tests/fixtures/cli-contract/counter.semantic-ir.json");
    const REQUIRED: [&str; 4] = ["package", "obligation", "tool", "artifact"];

    const BRAKING: &str = "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.temporal.infinite-trace/v1\";\n\
         hybrid Braking using p {\n\
           mode Moving invariant { v >= 0 and v <= 20 and a >= 1 and a <= 2 }\n\
             flow { v' = -a; a' = 0; }\n\
             transition to Stopped when { v = 0 } reset { v = 0 };\n\
           mode Stopped invariant { v = 0 }\n\
             flow { v' = 0; a' = 0; }\n\
         }\n\
         temporal SlowEnough using p over (h: Braking) clock \"model-time\" \
         on origin { always holds(h.v < 30) }\n";

    /// A directory holding the counter program, its model and initial snapshot.
    struct Case {
        directory: tempfile::TempDir,
        /// Whether the request names the counter model.
        models: bool,
    }

    impl Case {
        fn new() -> Self {
            let directory = tempfile::tempdir().unwrap();
            let write = |name: &str, bytes: &[u8]| {
                std::fs::write(directory.path().join(name), bytes).unwrap();
            };
            write("unit.native", UNIT.as_bytes());
            write("counter.json", MODEL);
            write(
                "start.json",
                json!({"format": "filament.state.snapshot/v1",
                    "identity": {"authority": "contracts", "identity": "queue-start"},
                    "observation": "current", "model": {"identity": "test/counter"},
                    "anchor": {"kind": "initialization", "name": "queue-start"},
                    "populations": [{"population": "ix://test/counter/counters", "complete": true,
                        "objects": [{"key": "queue-east", "type": "ix://test/counter/Counter",
                            "fields": {"value": {"integer": "0"}}}]}]})
                .to_string()
                .as_bytes(),
            );
            Self {
                directory,
                models: true,
            }
        }

        fn violating() -> Self {
            let case = Self::new();
            let unit = UNIT
                .replace(
                    "profile m = \"filament.model.complete/v1\";\n",
                    "profile m = \"filament.model.complete/v1\";\nprofile t = \"filament.temporal.infinite-trace/v1\";\n",
                )
                .replace(
                "invariant Bounded using m on Queue::Counter at current { self.value <= 2 }",
                r#"temporal Bounded using t over (q: Queue::Counter) clock "model-steps"
                 on origin { always holds(q.value < 0) }"#,
                );
            assert_ne!(
                unit, UNIT,
                "the seeded temporal claim replacement must apply"
            );
            std::fs::write(case.directory.path().join("unit.native"), unit).unwrap();
            case
        }

        /// The hybrid braking program: no model, and its obligation is
        /// `unrepresented` in the target text.
        fn braking() -> Self {
            let case = Self::new();
            std::fs::write(case.directory.path().join("unit.native"), BRAKING).unwrap();
            Self {
                models: false,
                ..case
            }
        }

        fn request(&self, name: &str, member: &Value, revision: u64) -> Vec<u8> {
            serde_json::to_vec(&json!({"format": "native-run/1", "request": {
                "models": if self.models {
                    json!([{"format": "semantic-ir/2.0.0", "source": {"file": "counter.json",
                        "authority": "contracts", "identity": "counter-reference",
                        "document": "CounterInput", "formal_revision": 1}}])
                } else {
                    json!([])
                },
                "program": {"source": {"file": "unit.native", "authority": "export-contracts",
                    "identity": "contracts:counter", "document": "Counter",
                    "formal_revision": revision}},
                name: member}}))
            .unwrap()
        }

        fn run(
            &self,
            selection: ExportSelection,
            bytes: &[u8],
            overrides: &RequestOverrides<'_>,
        ) -> Result<RunResult> {
            super::super::run_selected_bytes(
                self.directory.path(),
                bytes,
                selection,
                CommandRunLimits::default(),
                overrides,
            )
        }

        /// The ordinary export of `member`, as its result value.
        fn export(&self, member: &Value) -> Value {
            let bytes = self.request("export", member, 1);
            let result = self
                .run(
                    ExportSelection::Ordinary,
                    &bytes,
                    &RequestOverrides::default(),
                )
                .unwrap();
            result.value.as_value().clone()
        }

        fn evidence(&self, member: &Value) -> Result<RunResult> {
            self.evidence_at(member, 1, &RequestOverrides::default())
        }

        fn evidence_at(
            &self,
            member: &Value,
            revision: u64,
            overrides: &RequestOverrides<'_>,
        ) -> Result<RunResult> {
            let bytes = self.request("export_evidence", member, revision);
            self.run(ExportSelection::Evidence, &bytes, overrides)
        }

        fn evidence_with_host(
            &self,
            member: &Value,
            host: &fsl_export::tools::HostTools,
        ) -> Result<RunResult> {
            let bytes = self.request("export_evidence", member, 1);
            run_with_host(
                self.directory.path(),
                &bytes,
                member,
                CommandRunLimits::default(),
                &RequestOverrides::default(),
                host,
            )
        }
    }

    fn tla() -> Value {
        json!({"profile": "filament.output.tla2/v1", "obligations": ["Bounded"],
            "minimum_fidelity": "any", "initial": "start.json"})
    }

    fn lean() -> Value {
        json!({"profile": "filament.output.lean4/v1", "obligations": ["Bounded"],
            "minimum_fidelity": "any", "initial": "start.json"})
    }

    /// An evidence member over the counter's `Bounded` obligation: a genuine
    /// assembled package, and the original export as the nested `export`.
    fn bound(case: &Case) -> Value {
        let package = case.export(&tla())["export"]["package"].clone();
        assert!(package.is_object(), "{package}");
        json!({"package": package, "obligation": "Bounded", "tool": "tlc",
            "artifact": "bounded.cfg", "export": tla()})
    }

    fn assembled(case: &Case, member: &Value) -> Assembled {
        let bytes = case.request("export_evidence", member, 1);
        let body = member.as_object().unwrap();
        match binding::bind(
            case.directory.path(),
            &bytes,
            body,
            CommandRunLimits::default(),
            &RequestOverrides::default(),
        )
        .unwrap()
        {
            binding::Binding::Bound(assembled) => *assembled,
            binding::Binding::Unchanged(result) => {
                panic!("unexpected re-derivation: {}", result.value)
            }
        }
    }

    fn trace_with_initial_counter_value(assembled: &Assembled, value: i64) -> Vec<u8> {
        let target_text = assembled.export["target_text"].as_str().unwrap();
        let variables = target_text
            .lines()
            .find_map(|line| line.strip_prefix("VARIABLES "))
            .unwrap()
            .split(',')
            .map(str::trim)
            .map(str::to_owned)
            .collect::<Vec<_>>();
        let values = variables
            .iter()
            .map(|variable| {
                (
                    variable.clone(),
                    json!({"queue-east": {"fld_value": value}}),
                )
            })
            .collect::<serde_json::Map<_, _>>();
        serde_json::to_vec(&json!({
            "vars": variables,
            "counterexample": {
                "state": [[1, values]],
                "action": []
            }
        }))
        .unwrap()
    }

    fn refused_at(result: Result<RunResult>, path: &str) {
        match result {
            Err(RunCause::ExportRequest {
                path: actual,
                cause: "invalid-value",
                ..
            }) => assert_eq!(actual, path),
            Err(other) => panic!("expected a refusal at {path}: {other}"),
            Ok(result) => panic!("expected a refusal at {path}: {}", result.value),
        }
    }

    fn member() -> Value {
        json!({"package": {}, "obligation": "Low", "tool": "lean", "artifact": "proof.lean"})
    }

    fn run_member(member: &Value) -> Result<RunResult> {
        let bytes = serde_json::to_vec(&json!({
            "format": "native-run/1", "request": {"models": [], "export_evidence": member}
        }))
        .unwrap();
        run(
            Path::new("."),
            &bytes,
            member,
            CommandRunLimits::default(),
            &RequestOverrides::default(),
        )
    }

    #[test]
    #[trace("FR-1022-AC-18")]
    fn reference_snapshot_values_reuse_the_source_population_identity() {
        let case = Case::new();
        let member = bound(&case);
        let assembled = assembled(&case, &member);
        let system = assembled.replay.model_system().unwrap();
        let target_key = system
            .populations()
            .first()
            .and_then(|population| population.member_types.first())
            .unwrap();
        let target = system.reference_model().type_identity(target_key).unwrap();
        let converted = super::replay::snapshot_value(
            &json!("queue-east"),
            &filament_exact::ValueType::Reference(target),
            false,
            "unused-owner",
            &system,
            &[],
        )
        .unwrap();
        let source = serde_json::from_slice::<Value>(
            &std::fs::read(case.directory.path().join("start.json")).unwrap(),
        )
        .unwrap();

        assert_eq!(
            converted["present"]["reference"]["population"],
            source["populations"][0]["population"]
        );
        assert_eq!(converted["present"]["reference"]["key"], "queue-east");
    }

    #[test]
    #[trace("FR-1022-AC-2", "FR-1022-AC-18")]
    fn native_replay_settles_seeded_violation_and_rejects_mutated_or_unavailable_initial() {
        let case = Case::violating();
        let member = bound(&case);
        let mut assembled = assembled(&case, &member);
        let versions = json!({"tlc": "test-runtime"});

        let valid = trace_with_initial_counter_value(&assembled, 0);
        let settled = settle_trace(&member, &assembled, &valid, &versions).unwrap();
        assert_eq!(settled.exit_code, 10, "{}", settled.value);
        assert_eq!(
            settled.value.as_value()["export_evidence"]["value"],
            "refuted"
        );
        assert_eq!(
            settled.value.as_value()["export_evidence"]["basis"]["kind"],
            "native-replay"
        );

        let mutated = trace_with_initial_counter_value(&assembled, 1);
        let observed = settle_trace(&member, &assembled, &mutated, &versions).unwrap();
        assert_eq!(observed.exit_code, 22);
        assert_eq!(
            observed.value.as_value()["export_evidence"]["value"],
            "inconclusive"
        );

        assembled.replay.initial = None;
        let no_initial = settle_trace(&member, &assembled, &valid, &versions).unwrap();
        assert_eq!(no_initial.exit_code, 22);
        assert_eq!(
            no_initial.value.as_value()["export_evidence"]["value"],
            "inconclusive"
        );
    }

    /// Supplied native records qualify transport, not allocator exhaustion.
    #[test]
    #[trace("FR-262-AC-14", "FR-286-AC-43")]
    fn native_export_replay_allocation_precedes_inconclusive_evidence() {
        let case = Case::violating();
        let member = bound(&case);
        let assembled = assembled(&case, &member);
        let bytes = trace_with_initial_counter_value(&assembled, 0);
        let text = assembled.export["target_text"].as_str().unwrap();
        let names = assembled.export["name_map"].as_array().unwrap();
        let decoded = tlc::decode_trace(&bytes, text, names).unwrap();
        let error = settle_reproduction(
            &member,
            &assembled,
            Err(fsl_eval::simulation::ExpansionStop::allocation(9191)),
            &decoded,
            &json!({"tlc": "test-runtime"}),
        )
        .unwrap_err();
        assert!(matches!(
            &error,
            RunCause::NativeConstruction {
                requested: 9191,
                location: None,
            }
        ));
        let failure = crate::command::RunError::new(error, crate::Sources::default());
        let document: Value = serde_json::from_slice(
            &failure
                .outcome_document(fsl_replay::Operation::Export)
                .to_bytes()
                .unwrap(),
        )
        .unwrap();
        assert_eq!(document["category"], "incomplete");
        let diagnostic = &document["diagnostics"][0];
        assert_eq!(diagnostic["code"], "resource_exhausted");
        assert_eq!(diagnostic["cause"], "allocation-failed");
        assert_eq!(diagnostic["details"]["requested"], "9191");
        for absent in ["location", "setting", "bound", "limit"] {
            assert!(diagnostic["details"].get(absent).is_none());
        }
    }

    /// Shape defects are refused at their own evidence member.
    #[test]
    #[trace("FR-1022-AC-4")]
    fn malformed_evidence_refuses_at_its_member() {
        for (name, value, cause) in [
            ("package", json!(false), "wrong-value-kind"),
            ("obligation", json!(""), "invalid-value"),
            ("tool", json!("observer"), "invalid-value"),
            ("artifact", Value::Null, "wrong-value-kind"),
            ("log", json!("proof accepted"), "unknown-member"),
        ] {
            let mut input = member();
            input[name] = value;
            let error = run_member(&input).unwrap_err();
            match error {
                RunCause::ExportRequest {
                    path,
                    cause: actual,
                    ..
                } => {
                    assert_eq!(path, format!("/export_evidence/{name}"));
                    assert_eq!(actual, cause);
                }
                other => panic!("expected evidence member refusal: {other}"),
            }
        }
        for name in REQUIRED {
            let mut input = member();
            input.as_object_mut().unwrap().remove(name);
            let error = run_member(&input).unwrap_err();
            assert!(
                matches!(error, RunCause::ExportRequest { ref path, cause: "missing-member", .. }
                if path == &format!("/export_evidence/{name}")),
                "{error}"
            );
        }
    }

    /// The optional `trace` and `export` members are admitted in their own
    /// kind and refused at themselves otherwise.
    #[test]
    #[trace("FR-1022-AC-4")]
    fn the_optional_members_are_admitted_in_their_own_kind() {
        for (name, value, cause, tool) in [
            ("trace", json!(false), "wrong-value-kind", "tlc"),
            ("trace", json!(""), "invalid-value", "tlc"),
            ("trace", json!("t.json"), "invalid-value", "lean"),
            ("trace", json!("t.json"), "invalid-value", "tlaps"),
            ("export", json!("export"), "wrong-value-kind", "tlc"),
            ("export", Value::Null, "wrong-value-kind", "tlc"),
        ] {
            let mut input = member();
            input["tool"] = json!(tool);
            input[name] = value;
            match run_member(&input).unwrap_err() {
                RunCause::ExportRequest {
                    path,
                    cause: actual,
                    ..
                } => {
                    assert_eq!(path, format!("/export_evidence/{name}"));
                    assert_eq!(actual, cause);
                }
                other => panic!("expected a refusal at {name}: {other}"),
            }
        }
        let case = Case::new();
        for tool in ["tlc", "apalache"] {
            let mut input = bound(&case);
            input["tool"] = json!(tool);
            input["trace"] = json!("trace.json");
            assert_eq!(case.evidence(&input).unwrap().exit_code, 21, "{tool}");
        }
    }

    /// AC-3's pending stopgap is gone; unsupported projections settle through
    /// the typed evidence result after binding and before any tool probe.
    #[test]
    #[trace("FR-1022-AC-3", "FR-1022-AC-20", "FR-1022-AC-23")]
    fn a_bound_unsupported_projection_has_a_settled_evidence_result() {
        let case = Case::new();
        let mut input = bound(&case);
        input["tool"] = json!("apalache");
        let result = case.evidence(&input).unwrap();
        assert_eq!(result.exit_code, 21);
        let document = &result.value.as_value()["export_evidence"];
        assert_eq!(document["tool"], "apalache");
        assert_eq!(document["value"], "unsupported");
        assert_eq!(
            document["diagnostics"][0]["code"],
            "unsupported-requested-capability"
        );
        assert_eq!(document["package"], input["package"]);
        assert!(!result
            .value
            .as_value()
            .to_string()
            .contains("unimplemented_capability"));
    }

    /// Missing host tools and sandbox support settle before the nonexistent
    /// caller artifact can be admitted or executed.
    #[test]
    #[trace("FR-1022-AC-1", "FR-1022-AC-15", "FR-1022-AC-20", "FR-1022-AC-23")]
    fn unavailable_lean_host_and_sandbox_are_typed_skips_before_artifact_reads() {
        let case = Case::new();
        let export = lean();
        let package = case.export(&export)["export"]["package"].clone();
        let input = json!({
            "package": package,
            "obligation": "Bounded",
            "tool": "lean",
            "artifact": "missing-proof.lean",
            "export": export,
        });

        let missing_tool = case
            .evidence_with_host(&input, &fsl_export::tools::HostTools::default())
            .unwrap();
        assert_eq!(missing_tool.exit_code, 21);
        assert_eq!(
            missing_tool.value.as_value()["export_evidence"]["value"],
            "unsupported"
        );
        assert_eq!(
            missing_tool.value.as_value()["export_evidence"]["diagnostics"][0]["code"],
            "tool-unavailable"
        );
        assert_eq!(
            missing_tool.value.as_value()["export_evidence"]["tool"],
            "lean"
        );

        let sandbox_missing = fsl_export::tools::HostTools::for_test(
            Path::new("/bin/echo"),
            Path::new("/bin/echo"),
            Path::new("/definitely/missing/fsl-bwrap"),
        );
        let no_sandbox = case.evidence_with_host(&input, &sandbox_missing).unwrap();
        assert_eq!(no_sandbox.exit_code, 21);
        assert_eq!(
            no_sandbox.value.as_value()["export_evidence"]["value"],
            "unsupported"
        );
        assert_eq!(
            no_sandbox.value.as_value()["export_evidence"]["diagnostics"][0]["code"],
            "tool-unavailable"
        );
        assert_eq!(
            no_sandbox.value.as_value()["export_evidence"]["tool"],
            "sandbox"
        );
    }

    /// The re-derivation is the ordinary export of the same request: the same
    /// package, records, text and name map.
    #[test]
    #[trace("FR-1022-AC-7")]
    fn re_derivation_equals_the_ordinary_export() {
        let case = Case::new();
        let bytes = case.request("export_evidence", &bound(&case), 1);
        let request = super::super::request::read(&tla(), &Default::default()).unwrap();
        let derived = match super::super::assemble_for_evidence(
            case.directory.path(),
            &bytes,
            &request,
            CommandRunLimits::default(),
            &RequestOverrides::default(),
        )
        .unwrap()
        {
            super::super::Rederived::Assembled(assembled) => *assembled,
            super::super::Rederived::Outcome(result) => panic!("{}", result.value),
        };
        let ordinary = case.export(&tla());
        for key in ["package", "records", "target_text", "name_map"] {
            assert_eq!(derived.export[key], ordinary["export"][key], "{key}");
        }
        assert_eq!(derived.export, ordinary["export"]);
        assert_eq!(derived.records.len(), 1);
        assert!(derived.replay.model_system().is_some());
    }

    /// The tool fixes the profile: Lean re-derives under `lean4`, TLC under
    /// `tla2`, so a package of the other family is stale.
    #[test]
    #[trace("FR-1022-AC-7")]
    fn the_tool_fixes_the_profile() {
        let case = Case::new();
        let lean_package = case.export(&lean())["export"]["package"].clone();
        let mut input = json!({"package": lean_package, "obligation": "Bounded",
            "tool": "lean", "artifact": "proof.lean", "export": lean()});
        assert_eq!(case.evidence(&input).unwrap().exit_code, 21);
        // The default export (no nested member) of one obligation, no initial.
        let default = case.export(&json!({"profile": "filament.output.lean4/v1",
            "obligations": ["Bounded"], "minimum_fidelity": "any"}));
        input["package"] = default["export"]["package"].clone();
        input.as_object_mut().unwrap().remove("export");
        assert_eq!(case.evidence(&input).unwrap().exit_code, 21);
        input["tool"] = json!("tlc");
        refused_at(case.evidence(&input), "/export_evidence/package");
        input["tool"] = json!("lean");
        input["export"] = tla();
        refused_at(case.evidence(&input), "/export_evidence/export/profile");
    }

    /// Each member of the package, and an extra one, is compared.
    #[test]
    #[trace("FR-1022-AC-8")]
    fn a_tampered_package_refuses_at_the_package() {
        type Tamper = Box<dyn Fn(&mut Value)>;
        let case = Case::new();
        let original = bound(&case);
        let mut changes: Vec<(&str, Tamper)> = vec![
            (
                "identity",
                Box::new(|p| p["source_package"]["identity"] = json!("other")),
            ),
            (
                "version",
                Box::new(|p| p["source_package"]["version"] = json!("2")),
            ),
            (
                "profile",
                Box::new(|p| p["target_profile"] = json!("filament.output.lean4/v1")),
            ),
            (
                "generator identity",
                Box::new(|p| p["generator"]["identity"] = json!("other")),
            ),
            (
                "generator version",
                Box::new(|p| p["generator"]["version"] = json!("0.0.0")),
            ),
            ("extra member", Box::new(|p| p["extra"] = json!(true))),
            (
                "missing member",
                Box::new(|p| {
                    p.as_object_mut().unwrap().remove("generator");
                }),
            ),
        ];
        for limit in ["export.output_bytes", "export.nodes", "export.work_units"] {
            changes.push((
                limit,
                Box::new(move |p| {
                    let bound = p["limits"][limit].as_u64().unwrap();
                    p["limits"][limit] = json!(bound + 1);
                }),
            ));
        }
        for (name, change) in changes {
            let mut input = original.clone();
            change(&mut input["package"]);
            let result = case.evidence(&input);
            assert!(
                matches!(&result, Err(RunCause::ExportRequest { path, .. })
                    if path == "/export_evidence/package"),
                "{name}: {result:?}"
            );
        }
    }

    /// A source revision bump re-derives another package, so the old one is stale.
    #[test]
    #[trace("FR-1022-AC-8")]
    fn a_revision_bump_refuses_at_the_package() {
        let case = Case::new();
        let result = case.evidence_at(&bound(&case), 2, &RequestOverrides::default());
        refused_at(result, "/export_evidence/package");
    }

    /// The obligation's record is checked before the package is compared.
    #[test]
    #[trace("FR-1022-AC-6")]
    fn the_obligation_is_checked_before_the_package() {
        let case = Case::new();
        for obligation in ["CanInc", "Nope"] {
            let nested = json!({"profile": "filament.output.tla2/v1", "obligations": [obligation],
                "minimum_fidelity": "any", "initial": "start.json"});
            // A stale package beside a refused or unnamed record.
            let input = json!({"package": {}, "obligation": obligation, "tool": "tlc",
                "artifact": "x.cfg", "export": nested});
            refused_at(case.evidence(&input), "/export_evidence/obligation");
        }
    }

    /// The nested export is read by the export reader and refuses what an
    /// evidence run cannot do.
    #[test]
    #[trace("FR-1022-AC-5")]
    fn a_nested_export_refuses_what_an_evidence_cannot_run() {
        let case = Case::new();
        let original = bound(&case);
        for (name, value, path) in [
            ("output", json!({"file": "out.tla"}), "output"),
            ("observer", json!("tlc"), "observer"),
            ("obligations", json!(["CanInc"]), "obligations"),
            ("profile", json!("filament.output.lean4/v1"), "profile"),
        ] {
            let mut input = original.clone();
            input["export"][name] = value;
            refused_at(
                case.evidence(&input),
                &format!("/export_evidence/export/{path}"),
            );
        }
        assert!(!case.directory.path().join("out.tla").exists());
    }

    /// A re-derivation that stops `incomplete` is the evidence outcome,
    /// unchanged, and a limit given twice is refused as the export refuses it.
    #[test]
    #[trace("FR-1022-AC-9", "FR-1022-AC-19")]
    fn an_incomplete_re_derivation_is_the_evidence_outcome() {
        let case = Case::new();
        let mut input = bound(&case);
        input["export"]["limits"] = json!({"export.output_bytes": 1});
        let result = case.evidence(&input).unwrap();
        assert_eq!(result.exit_code, 22);
        let export = &result.value.as_value()["export"];
        assert_eq!(export["status"], "incomplete");
        assert_eq!(export["cause"]["setting"], "export.output_bytes");
        // The same bound as a caller limit applies to the default export.
        let limits =
            std::collections::BTreeMap::from([(fsl_foundation::Setting::ExportOutputBytes, 1)]);
        let overrides = RequestOverrides {
            limits: Some(&limits),
            ..RequestOverrides::default()
        };
        let mut plain = bound(&case);
        let result = case.evidence_at(&plain, 1, &overrides).unwrap();
        assert_eq!(result.exit_code, 22);
        // Given in both places, it is refused.
        plain["export"]["limits"] = json!({"export.output_bytes": 5});
        match case.evidence_at(&plain, 1, &overrides) {
            Err(RunCause::ClauseRequest { member, reason }) => {
                assert_eq!(member, "limits");
                assert!(reason.contains("export.output_bytes"), "{reason}");
            }
            other => panic!("expected the doubled limit refusal: {other:?}"),
        }
    }

    /// An `unrepresented` record is refused at the obligation, and that
    /// refusal precedes the package comparison (the package here is stale).
    #[test]
    #[trace("FR-1022-AC-6")]
    fn an_unrepresented_record_refuses_at_the_obligation() {
        let case = Case::braking();
        let input = json!({"package": {}, "obligation": "SlowEnough", "tool": "tlc",
            "artifact": "slow.cfg"});
        refused_at(case.evidence(&input), "/export_evidence/obligation");
    }

    /// A defect the export reader finds in the nested object is reported at
    /// the member's own pointer in the evidence request.
    #[test]
    #[trace("FR-1022-AC-5")]
    fn a_nested_reader_defect_names_its_evidence_pointer() {
        let case = Case::new();
        let mut input = bound(&case);
        input["export"]["profile"] = json!("filament.output.nope/v1");
        refused_at(case.evidence(&input), "/export_evidence/export/profile");
        let mut input = bound(&case);
        input["export"]["limits"] = json!({"export.bogus": 1});
        match case.evidence(&input) {
            Err(RunCause::ClauseRequest { member, .. }) => {
                assert_eq!(member, "/export_evidence/export/limits/export.bogus");
            }
            other => panic!("expected a limit refusal: {other:?}"),
        }
    }
}
