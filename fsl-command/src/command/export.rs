// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1015 (FSpec FR-817): a `native-run/1` request's `export` member asks for
//! a TLA+ or Lean text of the program's checked package. This module reads the
//! member, compiles the program, runs the mapper, writes the
//! `filament.export-outcome/v1` document and, when a file is named and a
//! package was assembled, the target file.

mod evidence;
mod lower;
mod map;
mod request;
mod tools;

use super::{
    check_sources, intake_with_bytes, output::NativeResult, output_file, wire, CommandRunLimits,
    ExportSelection, FileCounts, RequestOverrides, Result, RunCause, RunResult,
};
use filament_semantic_value::catalog::Category;
use fsl_replay::{OutcomeDocument, OutcomeStage};
use ix_trace_rs::implements;
use request::Request;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

/// FSpec FR-298's disposition of one record, as FR-269 names it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Disposition {
    Preserved,
    Conditional,
    Unrepresented,
    Refused,
}

impl Disposition {
    const fn name(self) -> &'static str {
        match self {
            Self::Preserved => "preserved",
            Self::Conditional => "conditional",
            Self::Unrepresented => "unrepresented",
            Self::Refused => "refused",
        }
    }
}

/// One FSpec FR-298 record: the obligation's disposition, its conditions and
/// causes, and the half-open byte regions of the text that represent it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Record {
    pub(super) obligation: String,
    pub(super) disposition: Disposition,
    pub(super) conditions: Vec<Value>,
    pub(super) causes: Vec<Value>,
    pub(super) regions: Vec<(usize, usize)>,
}

impl Record {
    fn value(&self) -> Value {
        json!({
            "obligation": self.obligation,
            "disposition": self.disposition.name(),
            "conditions": self.conditions,
            "causes": self.causes,
            "regions": self.regions.iter().map(|(start, end)| json!([start, end])).collect::<Vec<_>>(),
        })
    }

    /// Whether this record fails `floor` (FSpec FR-811 "The fidelity floor").
    fn fails(&self, floor: request::Floor) -> bool {
        match floor {
            request::Floor::Any => false,
            request::Floor::Conditional => matches!(
                self.disposition,
                Disposition::Unrepresented | Disposition::Refused
            ),
            request::Floor::Preserved => self.disposition != Disposition::Preserved,
        }
    }
}

/// What the mapper made of the request.
pub(super) enum Mapped {
    /// Text, its name map and one record per obligation.
    Assembled {
        text: String,
        name_map: Vec<Value>,
        records: Vec<Record>,
        /// The first obligation the target can state and this build does
        /// not lower.
        unlowered: Option<Unlowered>,
        /// The `export.work_units` the node charges spent.
        work: u64,
        /// The output regions the text writes, one `export.work_units` each.
        regions_written: u64,
    },
    /// A denied export charge: the setting that stopped it and its bound.
    Incomplete { setting: &'static str, bound: u64 },
}

/// An obligation the mapper met and does not lower (FSpec FR-811: a mapper
/// failure, never a record).
pub(super) struct Unlowered {
    pub(super) obligation: String,
    pub(super) construct: String,
    /// What the build does not lower; empty when the whole construct is not.
    pub(super) detail: String,
    /// The node the construct is at, and its FR-203 region.
    pub(super) node: String,
    pub(super) locus: Value,
    /// Whether the mapper broke its own invariant, a defect and not a
    /// construct it does not lower yet.
    pub(super) fault: bool,
}

/// The facts of the compiled program the outcome's `package` member names.
struct Program {
    identity: String,
    version: String,
}

/// Run the request at `directory`/`bytes` when it carries an `export` member.
///
/// # Errors
///
/// A refusal of the request, of its program, or a mapper failure.
pub(super) fn run_bytes(
    directory: &Path,
    bytes: &[u8],
    limits: CommandRunLimits,
    overrides: &RequestOverrides<'_>,
) -> Result<Option<RunResult>> {
    let document = admitted_document(bytes)?;
    run_document(directory, bytes, document, limits, overrides)
}

/// Execute an explicit export selection from the same bounded raw bytes.
pub(super) fn run_selected_bytes(
    directory: &Path,
    bytes: &[u8],
    selection: ExportSelection,
    limits: CommandRunLimits,
    overrides: &RequestOverrides<'_>,
) -> Result<RunResult> {
    let document = admitted_document(bytes)?;
    // FR-1015: a defect inside a present `export` member keeps its own refusal.
    if selection == ExportSelection::Ordinary
        && document.get("format").and_then(Value::as_str)
            == Some(fsl_foundation::wire_format::WireFormat::RunRequest.as_str())
    {
        if let Some(member) = document
            .get("request")
            .and_then(Value::as_object)
            .and_then(|body| body.get("export"))
        {
            let given = overrides.spine_limits().export;
            request::read(member, &given)?;
        }
    }
    super::request_shape::admit(super::request_shape::Family::Export(selection), bytes)?;
    if let Some(result) = run_document(directory, bytes, document, limits, overrides)? {
        return Ok(result);
    }
    // No `export` member to run: the request's own reader names its defect.
    let compile = request_without_export(
        bytes,
        fsl_foundation::wire_format::WireFormat::CompileRequest,
    )?;
    let _: wire::CompileRequest = super::request(&compile)?;
    Err(RunCause::ClauseRequest {
        member: "/request".to_owned(),
        reason: "expected an object".to_owned(),
    })
}

fn run_document(
    directory: &Path,
    bytes: &[u8],
    document: crate::unique_json::Deep,
    limits: CommandRunLimits,
    overrides: &RequestOverrides<'_>,
) -> Result<Option<RunResult>> {
    if document.get("format").and_then(Value::as_str)
        != Some(fsl_foundation::wire_format::WireFormat::RunRequest.as_str())
    {
        return Ok(None);
    }
    let Some(body) = document.get("request").and_then(Value::as_object) else {
        return Ok(None);
    };
    if let Some(member) = body.get("export_evidence") {
        if body.contains_key("export") {
            return Err(RunCause::ClauseRequest {
                member: "export_evidence".to_owned(),
                reason: "export_evidence is exclusive with export".to_owned(),
            });
        }
        return evidence::run(directory, bytes, member, limits, overrides).map(Some);
    }
    let Some(member) = body.get("export") else {
        return Ok(None);
    };
    // FR-255 Behavior 16: an export applies each override its form reads.
    super::overrides::admit(
        if body.contains_key("package") {
            super::overrides::RunRoute::PackageExport
        } else {
            super::overrides::RunRoute::Export
        },
        overrides,
    )?;
    // FR-1031: an export beside a transfer is a selection conflict.
    if body.contains_key("refinement_transfer") {
        let present: Vec<&str> = std::iter::once("export")
            .chain(
                super::TRANSFER_EXCLUSIVE
                    .into_iter()
                    .map(|(name, _)| name)
                    .filter(|name| body.contains_key(*name)),
            )
            .collect();
        return Err(super::transfer_conflict(&present));
    }
    let given = overrides.spine_limits().export;
    let request = request::read(member, &given)?;
    for name in ["output", "handoff", "call_site"] {
        if body.contains_key(name) {
            return Err(RunCause::ClauseRequest {
                member: name.to_owned(),
                reason: "a compile member is not an export member; name the file in export.output"
                    .to_owned(),
            });
        }
    }
    let output = target_path(directory, &request, overrides)?;
    let package_program = body.get("package").map(source_package).transpose()?;
    if let Some(program) = package_program {
        let package_request_bytes =
            request_without_export(bytes, fsl_foundation::wire_format::WireFormat::RunRequest)?;
        let package_request: wire::Request = super::request(&package_request_bytes)?;
        super::package_run::validate_request(&package_request)?;
        let Some(package) = package_request.package.as_ref() else {
            return Err(RunCause::ExportRequest {
                path: "/request/package".to_owned(),
                cause: "wrong-value-kind",
                reason: "the package selection is not an object".to_owned(),
            });
        };
        let admitted = super::package_run::admit(
            directory,
            &package_request,
            package,
            limits.dependent_bytes,
            request.initial.as_deref(),
            &overrides.spine_limits(),
        )?;
        let clauses = map::package_clauses(&admitted.package)?;
        let models = admitted
            .models
            .iter()
            .map(|model| model.text().as_bytes().to_vec())
            .collect::<Vec<_>>();
        let initial = admitted
            .snapshot
            .as_deref()
            .map(|bytes| {
                let document: Value =
                    serde_json::from_slice(bytes).map_err(|error| RunCause::ClauseRequest {
                        member: "/request/export/initial".to_owned(),
                        reason: format!("the snapshot is not JSON: {error}"),
                    })?;
                if document.get("format").and_then(Value::as_str)
                    != Some("filament.state.snapshot/v1")
                {
                    return Err(RunCause::ClauseRequest {
                        member: "/request/export/initial".to_owned(),
                        reason: "the file is not a filament.state.snapshot/v1 document".to_owned(),
                    });
                }
                Ok(document)
            })
            .transpose()?;
        let mapped = map::run(
            &admitted.package,
            &program.identity,
            &clauses,
            &models,
            initial.as_ref(),
            &request,
            &request.limits.effective(),
        )?;
        return finish(&request, &mapped, &program, output.as_deref());
    }
    let compile = request_without_export(
        bytes,
        fsl_foundation::wire_format::WireFormat::CompileRequest,
    )?;
    let compile: wire::CompileRequest = super::request(&compile)?;
    let mapped = compile_and_map(directory, &compile, &request, limits, overrides)?;
    finish(&request, &mapped.0, &mapped.1, output.as_deref())
}

/// Strip only the selected member, retaining every other value as borrowed
/// raw bytes. No admitted tree leaves its iterative owner, and conversion
/// into the existing typed reader never clones or serializes a deep Value.
fn request_without_export(
    bytes: &[u8],
    format: fsl_foundation::wire_format::WireFormat,
) -> Result<Vec<u8>> {
    let super::Object(envelope): super::Object<wire::Envelope<'_>> = serde_json::from_slice(bytes)?;
    let mut members: std::collections::BTreeMap<String, &serde_json::value::RawValue> =
        serde_json::from_str(envelope.request.get())?;
    members.remove("export");
    // FR-1022: an evidence run re-derives its export from the same request.
    members.remove("export_evidence");
    let request = serde_json::value::RawValue::from_string(
        serde_json::to_string(&members).map_err(RunCause::Output)?,
    )?;
    serde_json::to_vec(&wire::Envelope {
        format: format.as_str().to_owned(),
        request: &request,
    })
    .map_err(RunCause::Output)
}

/// FR-1047: a `native-run/1` envelope whose `request` is not a JSON object is
/// refused naming `/request`, before the request members are read.
pub(super) fn require_object_request(bytes: &[u8]) -> Result<()> {
    let Ok(super::Object(envelope)) =
        serde_json::from_slice::<super::Object<wire::Envelope<'_>>>(bytes)
    else {
        return Ok(());
    };
    if envelope.format == fsl_foundation::wire_format::WireFormat::RunRequest.as_str()
        && !envelope.request.get().starts_with('{')
    {
        return Err(RunCause::ClauseRequest {
            member: "/request".to_owned(),
            reason: "expected an object".to_owned(),
        });
    }
    Ok(())
}

/// The export entry's checks ahead of the shared run-request checks.
///
/// A request that lacks the selected export member is refused here, for its
/// missing members or for its own defect, so no run member it carries is
/// read.
#[implements("FR-1047-AC-17")]
pub(super) fn check_selected(bytes: &[u8], selection: ExportSelection) -> Result<()> {
    require_object_request(bytes)?;
    let selected = match selection {
        ExportSelection::Ordinary => "export",
        ExportSelection::Evidence => "export_evidence",
    };
    let lacks_member = serde_json::from_slice::<super::Object<wire::Envelope<'_>>>(bytes)
        .ok()
        .and_then(|super::Object(envelope)| {
            serde_json::from_str::<
                std::collections::BTreeMap<String, &serde_json::value::RawValue>,
            >(envelope.request.get())
            .ok()
        })
        .is_some_and(|request| !request.contains_key(selected));
    if lacks_member {
        admitted_document(bytes)?;
        super::request_shape::admit(super::request_shape::Family::Export(selection), bytes)?;
        if let Some(defect) = super::request_shape::lacking_export_member_defect(selection, bytes) {
            return Err(defect);
        }
    }
    Ok(())
}

/// Admit the raw tree before any selection or dependent file is inspected.
/// The shared reader preserves duplicate names until it can refuse them;
/// the typed envelope rejects additional top-level members.
pub(super) fn admitted_document(bytes: &[u8]) -> Result<crate::unique_json::Deep> {
    let document = crate::unique_json::read(bytes).map_err(|error| RunCause::ClauseRequest {
        member: "request".to_owned(),
        reason: error.to_string(),
    })?;
    if document.get("format").and_then(Value::as_str)
        == Some(fsl_foundation::wire_format::WireFormat::RunRequest.as_str())
    {
        let super::Object(_): super::Object<wire::Envelope<'_>> =
            serde_json::from_slice(bytes).map_err(RunCause::Json)?;
    }
    Ok(document)
}

/// Read the exact source identity/version pair an export request supplies
/// beside a checked package. Checked-package/v2 does not retain the source's
/// formal revision, so this route never derives it from package bytes.
fn source_package(value: &Value) -> Result<Program> {
    let refuse = |path: &str, cause, reason: &str| RunCause::ExportRequest {
        path: path.to_owned(),
        cause,
        reason: reason.to_owned(),
    };
    let Some(package) = value.as_object() else {
        return Err(refuse(
            "/request/package",
            "wrong-value-kind",
            "expected an object",
        ));
    };
    let Some(source) = package.get("source_package") else {
        return Err(refuse(
            "/request/package/source_package",
            "missing-member",
            "export over a checked package requires source_package",
        ));
    };
    let Some(source) = source.as_object() else {
        return Err(refuse(
            "/request/package/source_package",
            "wrong-value-kind",
            "expected an object",
        ));
    };
    if let Some(unknown) = source
        .keys()
        .find(|key| !matches!(key.as_str(), "identity" | "version"))
    {
        return Err(refuse(
            &format!("/request/package/source_package/{unknown}"),
            "unknown-member",
            "unknown source_package member",
        ));
    }
    let identity_path = "/request/package/source_package/identity";
    let identity = source
        .get("identity")
        .ok_or_else(|| refuse(identity_path, "missing-member", "required member is absent"))?;
    let Some(identity) = identity.as_str() else {
        return Err(refuse(
            identity_path,
            "wrong-value-kind",
            "expected a string",
        ));
    };
    if identity.is_empty() {
        return Err(refuse(identity_path, "invalid-value", "must not be empty"));
    }
    let version_path = "/request/package/source_package/version";
    let version = source
        .get("version")
        .ok_or_else(|| refuse(version_path, "missing-member", "required member is absent"))?;
    let Some(version) = version.as_str() else {
        return Err(refuse(
            version_path,
            "wrong-value-kind",
            "expected a string",
        ));
    };
    if version.is_empty() {
        return Err(refuse(version_path, "invalid-value", "must not be empty"));
    }
    Ok(Program {
        identity: identity.to_owned(),
        version: version.to_owned(),
    })
}

/// A valid `observer` this build cannot run (FSpec FR-817): `unsupported`,
/// raised after the request is read and its output path admitted, and before
/// any stage, so `last_stage` is null and no limit, floor or file applies.
fn unsupported_observer(request: &Request, observer: &str, output: Option<&Path>) -> RunResult {
    let path = "/request/export/observer";
    let reason = format!("observer `{observer}` is not run by this build");
    let mut export = json!({
        "format": "filament.export-outcome/v1",
        "mapping_profile_id": request.target.profile(),
        "target_family": request.target.family(),
        "status": "refused",
        "records": [],
        "refusal": {
            "code": "unsupported_projection",
            "cause": "unsupported-requested-capability",
            "capability": "observer",
            "observer": observer,
            "reason": reason,
            "details": {"path": path},
        },
    });
    if let Some(named) = output_name(request, output) {
        export["output"] = json!({"path": named, "bytes_written": 0});
    }
    let document = OutcomeDocument::new(fsl_replay::Operation::Export, None, Category::Unsupported)
        .with_export(export.clone())
        .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
            Some("unsupported-requested-capability"),
            "unsupported_projection",
            None,
            reason,
        )
        .with_details(Some(serde_json::Map::from_iter([(
            "path".to_owned(),
            Value::String(path.to_owned()),
        )])))]);
    RunResult {
        exit_code: Category::Unsupported.exit_code(),
        value: NativeResult::export_document(json!({"export": export})),
        outcome: Some(document),
        requirements: None,
        sources: crate::Sources::default(),
    }
}

/// Run TLC as an optional observer of a successfully mapped TLA+ module.
/// Absence is data (`tool-not-found`), not an FSL result or an error.
#[implements("FR-1018-AC-2")]
fn tlc_observer(text: &str, obligations: &[String]) -> Value {
    let Some(module_line) = text.lines().next() else {
        return json!({"outcome": "tool-error", "reason": "the mapped module is empty"});
    };
    let Some(module) = module_line
        .strip_prefix("---- MODULE ")
        .and_then(|line| line.strip_suffix(" ----"))
        .filter(|name| {
            !name.is_empty()
                && name
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        })
    else {
        return json!({"outcome": "tool-error", "reason": "the mapped module has no safe module name"});
    };
    let host = tools::HostTools::from_env();
    let probed = match tools::probe(tools::Tool::Tlc, &host) {
        Ok(probed) => probed,
        Err(unavailable) => {
            let outcome = if unavailable.missing {
                "tool-not-found"
            } else {
                "tool-unavailable"
            };
            return json!({"outcome": outcome, "tool": unavailable.tool, "reason": unavailable.reason});
        }
    };
    let Ok(sandbox) = tools::Sandbox::new() else {
        return json!({"outcome": "tool-error", "reason": "could not create an observer sandbox"});
    };
    let module_path = sandbox.path().join(format!("{module}.tla"));
    let config_path = sandbox.path().join(format!("{module}.cfg"));
    let invariants = obligations
        .iter()
        .map(|name| format!("INVARIANT {}", map::mangle("c_", name)))
        .collect::<Vec<_>>()
        .join("\n");
    let config = if invariants.is_empty() {
        "SPECIFICATION Spec\n".to_owned()
    } else {
        format!("SPECIFICATION Spec\n{invariants}\n")
    };
    if std::fs::write(&module_path, text).is_err() || std::fs::write(&config_path, config).is_err()
    {
        return json!({"outcome": "tool-error", "reason": "could not write the TLC inputs"});
    }
    let args = [
        std::ffi::OsString::from("-workers"),
        std::ffi::OsString::from("1"),
        std::ffi::OsString::from("-config"),
        config_path.file_name().unwrap_or_default().to_os_string(),
        module_path.file_name().unwrap_or_default().to_os_string(),
    ];
    let output = tools::run(
        &probed,
        &args,
        &sandbox,
        tools::RunBounds {
            wall: std::time::Duration::from_secs(120),
            rss_bytes: 2 * 1024 * 1024 * 1024,
            output_bytes: 4 * 1024 * 1024,
        },
    );
    let (code, stdout, stderr) = match output {
        tools::RunEnd::Exited {
            code,
            stdout,
            stderr,
        } => (code, stdout, stderr),
        tools::RunEnd::WallExceeded => {
            return json!({"outcome": "tool-error", "reason": "TLC wall-time limit exceeded"});
        }
        tools::RunEnd::MemoryExceeded => {
            return json!({"outcome": "tool-error", "reason": "TLC RSS limit exceeded"});
        }
        tools::RunEnd::OutputExceeded => {
            return json!({"outcome": "tool-error", "reason": "TLC output limit exceeded"});
        }
    };
    let stdout = String::from_utf8_lossy(&stdout);
    let stderr = String::from_utf8_lossy(&stderr);
    let report = format!("{stdout}\n{stderr}");
    let states = tlc_distinct_states(&report);
    let invariant_violation = report.lines().any(|line| {
        let line = line.trim();
        (line.starts_with("Error: Invariant ") || line.starts_with("Error: The invariant "))
            && line.ends_with(" is violated.")
    });
    if invariant_violation {
        if let Some(states) = states {
            return json!({"outcome": "completed", "reachable_states": states, "verdict": "violated",
                "tool_version": probed.version});
        }
        return json!({"outcome": "tool-error", "reason": report.trim()});
    }
    if code == Some(0) && !report.contains("Error:") {
        if let Some(states) = states {
            json!({"outcome": "completed", "reachable_states": states, "verdict": "holds",
                "tool_version": probed.version})
        } else {
            json!({"outcome": "tool-error", "reason": "TLC output has no recognized state-count summary"})
        }
    } else {
        json!({"outcome": "tool-error", "reason": report.trim()})
    }
}

/// Parse TLC's standard generated/distinct state summary, retaining support
/// for the older line spelling used by the test runner.
#[implements("FR-1018-AC-2")]
fn tlc_distinct_states(report: &str) -> Option<u64> {
    report.lines().find_map(|line| {
        let line = line.trim();
        if let Some((_, suffix)) = line.split_once(" states generated, ") {
            if let Some((count, _)) = suffix.split_once(" distinct states found") {
                return count.trim().parse().ok();
            }
        }
        line.split_once("Distinct states:")
            .and_then(|(_, count)| count.trim().parse().ok())
    })
}

/// The path the outcome's `output` member names: the member's spelling, else
/// the caller's path.
fn output_name(request: &Request, output: Option<&Path>) -> Option<String> {
    request
        .output
        .clone()
        .or_else(|| output.map(|path| path.display().to_string()))
}

/// Recover the checked bound's token region for the emitted `fsl:` map. The
/// maximum and population themselves come from the checked graph; source text
/// is consulted only to retain the authored token's byte span.
#[implements("FR-1035-AC-4")]
fn population_bound_region(
    source: &str,
    authority: &str,
    identity: &str,
    label: &str,
) -> Option<String> {
    let declaration = format!("bound {label} on ");
    let start_line = source
        .split_inclusive('\n')
        .scan(0usize, |offset, line| {
            let start = *offset;
            *offset += line.len();
            Some((start, line))
        })
        .find(|(_, line)| line.trim_start().starts_with(&declaration))?;
    let (line_start, line) = start_line;
    let start = line_start + line.find('[')?;
    let end = line_start + line.find(']')? + 1;
    Some(format!("{authority}/{identity}:{start}-{end}"))
}

/// The file the export writes: the member's, the caller's, or none. A path
/// that exists refuses before any stage runs (FR-1015).
fn target_path(
    directory: &Path,
    request: &Request,
    overrides: &RequestOverrides<'_>,
) -> Result<Option<PathBuf>> {
    let path = match (&request.output, overrides.output) {
        (Some(_), Some(_)) => return Err(RunCause::OutputGivenTwice),
        (Some(member), None) => Some(directory.join(member)),
        (None, supplied) => supplied.map(Path::to_path_buf),
    };
    if let Some(path) = &path {
        if path.symlink_metadata().is_ok() {
            return Err(RunCause::OutputExists { path: path.clone() });
        }
    }
    Ok(path)
}

#[implements("FR-255-AC-51")]
#[implements("FR-660-AC-10")]
fn compile_and_map(
    directory: &Path,
    compile: &wire::CompileRequest,
    request: &Request,
    limits: CommandRunLimits,
    overrides: &RequestOverrides<'_>,
) -> Result<(Mapped, Program, ReplayDerivation)> {
    if compile.program.extraction {
        return Err(RunCause::ExtractionRequiresRun);
    }
    if compile.program.sources.len() != 1 {
        return Err(RunCause::ClauseRequest {
            member: "program".to_owned(),
            reason: "an export names one program source".to_owned(),
        });
    }
    let counts = FileCounts {
        programs: compile
            .libraries
            .as_ref()
            .map_or(0, Vec::len)
            .saturating_add(1),
        models: compile.models.as_ref().map_or(0, Vec::len),
        observations: usize::from(request.initial.is_some()),
        extensions: compile.extensions.len(),
    };
    let mut intake = intake_with_bytes(directory, counts, limits.dependent_bytes)?;
    let selection = &compile.program.sources[0];
    let source = intake.source(selection, "program.sources[0].source")?;
    super::require_native_header(source.source())?;
    let program = Program {
        identity: super::package_name(source.source().identity()),
        version: selection.identity.formal_revision.to_string(),
    };
    let initial = request
        .initial
        .as_deref()
        .map(|file| {
            let bytes = intake.file(file, intake.remaining)?;
            let refuse = |reason: String| RunCause::ClauseRequest {
                member: "/request/export/initial".to_owned(),
                reason,
            };
            let document = serde_json::from_slice::<Value>(&bytes)
                .map_err(|error| refuse(format!("`{file}` is not a JSON document: {error}")))?;
            if document.get("format").and_then(Value::as_str) != Some("filament.state.snapshot/v1")
            {
                return Err(refuse(format!(
                    "`{file}` is not a filament.state.snapshot/v1 document"
                )));
            }
            let supplied =
                fsl_replay::spine::SuppliedObservation::from_document(file, bytes.clone())
                    .map_err(|error| RunCause::ClauseRequest {
                        member: "/request/export/initial".to_owned(),
                        reason: format!("`{file}` is not an admitted snapshot: {error}"),
                    })?;
            let snapshots = fsl_semantics::model::observation::DocumentProvision::from([(
                supplied.reference.clone(),
                supplied.bytes,
            )]);
            Ok(InitialSnapshot {
                document,
                reference: supplied.reference,
                snapshots,
            })
        })
        .transpose()?;
    let spine_limits = overrides.spine_limits();
    let effective = request.limits.effective();
    let mapped =
        check_sources(
            compile,
            None,
            &mut intake,
            std::slice::from_ref(&source),
            false,
            spine_limits,
            None,
            None,
            super::SourceClockSelections::Complete,
            |_intake,
             checked,
             selections,
             _points,
             packages,
             _,
             _libraries,
             models,
             _inventory,
             definition_catalog,
             failure| {
                let cancel = filament_exact::Cancel::new();
                let result = fsl_replay::spine::package_with_temporal_selections(
                    &checked,
                    selections,
                    spine_limits.package,
                    &cancel,
                );
                let emitted = result.map_err(failure)?.into_value();
                let mut evidence = fsl_package::checked_package_evidence(
                    &packages,
                    &std::collections::BTreeMap::new(),
                )
                .map_err(admission_cause)?;
                super::handoff::supply_extension_definitions(&mut evidence, definition_catalog)
                    .map_err(super::handoff::AdmissionFailure::for_run)?;
                let mut budget = spine_limits.imports.native_join_budget();
                let admitted = fsl_package::admit_checked_package_with_catalog(
                    emitted.package().bytes(),
                    &evidence,
                    definition_catalog,
                    overrides.spine_limits().imports,
                    &mut budget,
                )
                .map_err(admission_cause)?;
                let graph = checked.package().checker_record();
                let clauses: Vec<map::ClauseFact> =
                    graph
                        .checked()
                        .state_clauses()
                        .iter()
                        .map(|clause| map::ClauseFact {
                            name: clause.name().to_owned(),
                            obligation: (clause.kind()
                                == filament_semantic_value::temporal::StateClauseKind::Invariant)
                                .then(|| clause.identity().clone()),
                            construct: "state/state_clause",
                            bounded: !clause.population_bounds().is_empty(),
                            population_bounds: clause
                                .population_bounds()
                                .iter()
                                .map(|bound| map::PopulationBound {
                                    label: bound.label.clone(),
                                    population: bound.population.node.clone(),
                                    maximum: bound.maximum,
                                    source_region: population_bound_region(
                                        source.source().text(),
                                        &source.source().identity().authority,
                                        &source.source().identity().identity,
                                        &bound.label,
                                    ),
                                })
                                .collect(),
                        })
                        .chain(graph.checked().temporal_clauses().iter().map(|node| {
                            map::ClauseFact {
                                name: node.clause().name().to_owned(),
                                obligation: Some(node.identity().clone()),
                                construct: "temporal/temporal_clause",
                                bounded: false,
                                population_bounds: Vec::new(),
                            }
                        }))
                        .chain(
                            graph
                                .hybrid_claim_sites()
                                .iter()
                                .map(|site| map::ClauseFact {
                                    name: site.name.clone(),
                                    obligation: Some(site.identity.clone()),
                                    construct: "temporal/temporal_clause",
                                    bounded: false,
                                    population_bounds: Vec::new(),
                                }),
                        )
                        .collect();
                let mapped = map::run(
                    &admitted,
                    &program.identity,
                    &clauses,
                    &models,
                    initial.as_ref().map(|snapshot| &snapshot.document),
                    request,
                    &effective,
                )?;
                Ok(ReplayDerivation {
                    checked,
                    cancel,
                    packages,
                    initial,
                    limits: spine_limits,
                    package_identity: program.identity.clone(),
                })
                .map(|derivation| (mapped, derivation))
            },
        )?;
    let (mapped, derivation) = mapped;
    Ok((mapped, program, derivation))
}

/// The initial snapshot admitted during the one export re-derivation.
struct InitialSnapshot {
    document: Value,
    reference: fsl_semantics::model::observation::DocumentRef,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
}

/// Native replay inputs retained from the export's existing compile pass.
struct ReplayDerivation {
    cancel: filament_exact::Cancel,
    checked: fsl_replay::spine::CheckedUnit,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    initial: Option<InitialSnapshot>,
    limits: fsl_replay::spine::SpineLimits,
    package_identity: String,
}

impl ReplayDerivation {
    /// Rebuild the native model runtime from the checked package and
    /// observation bytes retained by the same re-derivation pass.
    #[implements("FR-1022-AC-18")]
    fn model_system(&self) -> Option<fsl_eval::simulation::model::ModelSystem<'_>> {
        let initial = self.initial.as_ref()?;
        self.model_system_for(&initial.reference, &initial.snapshots)
    }

    /// Construct the same checked model system over one admitted trace state.
    /// The checked unit and selected source packages remain those retained by
    /// the original re-derivation; only its initial observation changes.
    #[implements("FR-1022-AC-18")]
    fn simulation_for<'a>(
        &'a self,
        reference: &fsl_semantics::model::observation::DocumentRef,
        snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    ) -> Option<fsl_eval::simulation::model::ModelSimulationRequest<'a>> {
        use fsl_analyze::analyze::document::DocumentSelection;
        use fsl_eval::simulation::model::{
            ExpansionLimits, ModelCheckInput, ModelSimulationRequest,
        };
        use fsl_replay::spine::DEFAULT_MODEL_MAX_CANDIDATES;

        let selected = fsl_analyze::analyze::document::SubjectSelection {
            initial_states: vec![DocumentSelection {
                authority: reference.authority.clone(),
                identity: reference.identity.clone(),
            }],
            universes: vec![DocumentSelection {
                authority: reference.authority.clone(),
                identity: reference.identity.clone(),
            }],
            ..Default::default()
        };
        let package = self.checked.package();
        let binding = selected
            .binding_with_source_packages(
                &self.packages,
                snapshots,
                package.checker_record().source_packages(),
            )
            .ok()?;
        Some(ModelSimulationRequest {
            input: ModelCheckInput::source(package),
            packages: binding.packages,
            normalization: self.limits.model,
            snapshots: binding.snapshots,
            initial: binding.initial,
            universes: binding.universes,
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: DEFAULT_MODEL_MAX_CANDIDATES,
            },
            meter: fsl_replay::spine::default_accounting(fsl_replay::spine::DEFAULT_WORK_UNITS),
            emit: self.limits.package.emit(),
        })
    }
    #[implements("FR-1022-AC-18", "FR-128-AC-20")]
    fn model_system_for<'a>(
        &'a self,
        reference: &fsl_semantics::model::observation::DocumentRef,
        snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    ) -> Option<fsl_eval::simulation::model::ModelSystem<'a>> {
        fsl_eval::simulation::model::ModelSystem::new_with_cancel(
            self.simulation_for(reference, snapshots)?,
            &self.cancel,
        )
        .ok()
    }

    #[implements("FR-1022-AC-18")]
    fn checked_subject(&self) -> Option<fsl_replay::CheckedSubject<'_>> {
        let initial = self.initial.as_ref()?;
        fsl_replay::checked_subject(
            &self.simulation_for(&initial.reference, &initial.snapshots)?,
            Vec::new(),
        )
    }
}

/// An export that assembled when an evidence request re-derived it.
struct Assembled {
    /// The `export` member of the outcome `finish` wrote: the package, the
    /// records, the text and the name map, as the ordinary export writes them.
    export: Value,
    /// One record per obligation, as the mapper made them.
    records: Vec<Record>,
    /// Typed package/model inputs retained by the same pass for native replay.
    replay: ReplayDerivation,
}

/// What re-deriving the export of an evidence request made of it.
enum Rederived {
    /// The export assembled.
    Assembled(Box<Assembled>),
    /// The export did not assemble: its own outcome, unchanged in code, cause
    /// and exit (a construct refusal, an `incomplete` export).
    Outcome(Box<RunResult>),
}

/// Re-derive the export `request` states over the program `bytes` carries
/// (FR-1022 "Binding by re-derivation"): the one compile and map of the
/// ordinary export and its `finish`, and no file written. The caller reads
/// `request` with the export request reader and fixes its floor.
///
/// # Errors
///
/// A refusal of the request, of its program, or a mapper failure.
#[implements("FR-1022-AC-7", "FR-1022-AC-9")]
fn assemble_for_evidence(
    directory: &Path,
    bytes: &[u8],
    request: &Request,
    limits: CommandRunLimits,
    overrides: &RequestOverrides<'_>,
) -> Result<Rederived> {
    let compile = request_without_export(
        bytes,
        fsl_foundation::wire_format::WireFormat::CompileRequest,
    )?;
    let compile: wire::CompileRequest = super::request(&compile)?;
    let (mapped, program, replay) =
        compile_and_map(directory, &compile, request, limits, overrides)?;
    let Some(result) = finish(request, &mapped, &program, None)? else {
        return Err(RunCause::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: "the export wrote no outcome".to_owned(),
        });
    };
    match &mapped {
        Mapped::Assembled { records, .. } if result.exit_code == Category::Success.exit_code() => {
            Ok(Rederived::Assembled(Box::new(Assembled {
                export: result.value.as_value()["export"].clone(),
                records: records.clone(),
                replay,
            })))
        }
        _ => Ok(Rederived::Outcome(Box::new(result))),
    }
}

#[ix_trace_rs::string_edge]
fn finish(
    request: &Request,
    mapped: &Mapped,
    program: &Program,
    output: Option<&Path>,
) -> Result<Option<RunResult>> {
    if let Some(observer) = request.observer.as_deref() {
        let can_observe = matches!(
            mapped,
            Mapped::Assembled {
                unlowered: None,
                records,
                ..
            } if records.iter().all(|record| record.disposition != Disposition::Unrepresented)
        );
        if !can_observe || observer != "tlc" || request.target != request::Target::Tla {
            return Ok(Some(unsupported_observer(request, observer, output)));
        }
    }
    let mut export = json!({
        "format": "filament.export-outcome/v1",
        "mapping_profile_id": request.target.profile(),
        "target_family": request.target.family(),
    });
    let category = match mapped {
        Mapped::Assembled {
            text,
            name_map,
            records,
            unlowered,
            work,
            regions_written,
        } => assembled(
            &mut export,
            request,
            program,
            records,
            (text, name_map),
            unlowered.as_ref(),
            work.saturating_add(*regions_written),
        )?,
        Mapped::Incomplete { setting, bound } => {
            incomplete(&mut export, setting, *bound);
            Category::Incomplete
        }
    };
    let written = match (mapped, category) {
        (Mapped::Assembled { text, .. }, Category::Success) => {
            if let Some(path) = output {
                output_file::write_new_file(path, text.as_bytes()).map_err(
                    |cause| match cause {
                        RunCause::Io { path, error } => RunCause::ExportOutput { path, error },
                        other => other,
                    },
                )?;
            }
            text.len()
        }
        _ => 0,
    };
    if category == Category::Success {
        if let (Some("tlc"), Mapped::Assembled { text, .. }) = (request.observer.as_deref(), mapped)
        {
            export["observer"] = tlc_observer(text, &request.obligations);
        }
    }
    if let Some(named) = output_name(request, output) {
        export["output"] = json!({"path": named, "bytes_written": written});
    }
    let mut document = OutcomeDocument::new(
        fsl_replay::Operation::Export,
        Some(OutcomeStage::S4),
        category,
    )
    .with_export(export.clone());
    if export["refusal"]["code"] == "unimplemented_capability" {
        let refusal = &export["refusal"];
        let text = |member: &str| refusal[member].as_str().unwrap_or_default().to_owned();
        document = document.with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
            Some("unimplemented-meaning"),
            "unimplemented_capability",
            None,
            format!("the export does not lower {}", text("construct")),
        )
        .with_details(Some(serde_json::Map::from_iter([(
            "capability".to_owned(),
            Value::String(text("capability")),
        )])))]);
    }
    Ok(Some(RunResult {
        exit_code: category.exit_code(),
        value: NativeResult::export_document(json!({"export": export})),
        outcome: Some(document),
        requirements: None,
        sources: crate::Sources::default(),
    }))
}

/// A denied charge: the limit reached (FSpec FR-817 `limit-reached`), and no
/// records, text or package.
fn incomplete(export: &mut Value, setting: &str, bound: u64) {
    export["status"] = json!("incomplete");
    export["cause"] = json!({
        "type": "limit-reached",
        "limit": setting.strip_prefix("export.").unwrap_or(setting),
        "value": bound,
        "setting": setting,
    });
    export["records"] = json!([]);
}

/// Fill `export` for an assembled mapping. The stop order is admission,
/// classification, the floor, then the text (FR-1015): below the floor the
/// request is `refused` with no package and no text; a representable
/// obligation this build does not lower is `unimplemented_capability` (the
/// classification stops at its node, before the floor); a text over
/// `export.output_bytes` is `incomplete`.
fn assembled(
    export: &mut Value,
    request: &Request,
    program: &Program,
    records: &[Record],
    (text, name_map): (&str, &[Value]),
    unlowered: Option<&Unlowered>,
    work: u64,
) -> Result<Category> {
    let effective = request.limits.effective();
    if let Some(unlowered) = unlowered {
        if unlowered.fault {
            return Err(RunCause::ExportMapper {
                construct: unlowered.construct.clone(),
                reason: format!(
                    "obligation `{}` is representable in {} and the mapper broke its own invariant{}",
                    unlowered.obligation,
                    request.target.profile(),
                    if unlowered.detail.is_empty() {
                        String::new()
                    } else {
                        format!(": {}", unlowered.detail)
                    }
                ),
            });
        }
        let family = request.target.family();
        export["status"] = json!("refused");
        export["refusal"] = json!({
            "code": "unimplemented_capability",
            "cause": "unimplemented-meaning",
            "capability": format!("export:{family}:{}", unlowered.construct),
            "target": family,
            "construct": unlowered.construct,
            "node": unlowered.node,
            "locus": unlowered.locus,
        });
        return Ok(Category::Unsupported);
    }
    export["records"] = json!(records.iter().map(Record::value).collect::<Vec<_>>());
    let failing: Vec<Value> = records
        .iter()
        .filter(|record| record.fails(request.floor))
        .map(Record::value)
        .collect();
    if !failing.is_empty() {
        export["status"] = json!("refused");
        export["refusal"] = json!({
            "code": "unsupported_projection",
            "cause": "below-fidelity-floor",
            "failing": failing,
        });
        return Ok(Category::Unsupported);
    }
    if work > effective.work_units {
        incomplete(export, "export.work_units", effective.work_units);
        return Ok(Category::Incomplete);
    }
    if u64::try_from(text.len()).map_or(true, |length| length > effective.output_bytes) {
        incomplete(export, "export.output_bytes", effective.output_bytes);
        return Ok(Category::Incomplete);
    }
    let application = fsl_replay::build_inventory(&fsl_route::Registry::new()).application;
    export["status"] = json!("assembled");
    export["package"] = json!({
        "source_package": {"identity": program.identity, "version": program.version},
        "target_profile": request.target.profile(),
        "generator": {"identity": application.name, "version": application.version},
        "limits": {
            "export.output_bytes": effective.output_bytes,
            "export.nodes": effective.nodes,
            "export.work_units": effective.work_units,
        },
    });
    export["module"] = json!(map::module_name(&program.identity));
    export["target_text"] = json!(text);
    export["name_map"] = json!(name_map);
    export["observer"] = Value::Null;
    Ok(Category::Success)
}

/// The cause of an admission refusal of the compiled package: the refusal's
/// own catalogued code, typed cause and pointer, and the identity at fault.
fn admission_cause(refusal: fsl_package::PackageAdmissionRefusal) -> RunCause {
    if let Some(fsl_package::PackageAdmissionReaderFailure::HostAllocationFailed(failure)) =
        refusal.reader_failure.as_deref()
    {
        return RunCause::AnalyzePackage {
            code: fsl_foundation::Code::RuntimeInvariant,
            cause: None,
            pointer: None,
            message: format!(
                "host allocation failed during {:?}: requested {} bytes after {} bytes were admitted",
                failure.stage, failure.requested, failure.consumed
            ),
        };
    }
    if let Some(fsl_package::PackageAdmissionReaderFailure::CatalogUnavailable(error)) =
        refusal.reader_failure.as_deref()
    {
        return RunCause::AnalyzePackage {
            code: fsl_foundation::Code::RuntimeInvariant,
            cause: Some("operation-catalog-unavailable".to_owned()),
            pointer: None,
            message: format!("operation-catalog-unavailable: {error}"),
        };
    }
    if let Some(limit) = refusal.limit {
        let pointer = refusal.pointer;
        let location = pointer.as_deref().unwrap_or("the emitted package");
        return RunCause::PackageReadLimit {
            message: format!(
                "the package the run compiled is not admitted: stage_limit_exceeded at {location}: {limit}"
            ),
            limit,
            pointer,
            plan_request: false,
        };
    }
    let cause = refusal.reader_cause();
    let fsl_package::PackageAdmissionRefusal {
        code,
        pointer,
        identity,
        ..
    } = refusal;
    let label = cause.as_ref().map_or_else(
        || code.as_str().to_owned(),
        |cause| format!("{}/{cause}", code.as_str()),
    );
    let mut message = format!("the package the run compiled is not admitted: {label}");
    if let Some(pointer) = &pointer {
        message.push_str(&format!(" at {pointer}"));
    }
    if let Some(identity) = &identity {
        message.push_str(&format!(" for {identity}"));
    }
    RunCause::AnalyzePackage {
        code,
        cause: cause.map(str::to_owned),
        pointer,
        message,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::command::RunError;
    use fsl_foundation::Code;
    use ix_trace_rs::trace;

    /// Raw duplicates must refuse before a missing source can be opened.
    #[test]
    #[trace("TC-104")]
    fn duplicate_envelope_members_refuse_before_source_io() {
        for bytes in [
            br#"{"format":"native-run/1","request":{"models":[],"models":[{}],"program":{"source":{"file":"absent.native"}},"export":{}}}"#.as_slice(),
            br#"{"format":"native-run/1","request":{"models":[],"program":{"source":{"file":"absent.native"}},"export":{"profile":"a","profile":"b"}}}"#.as_slice(),
            br#"{"format":"native-run/1","request":{},"request":{"export":{}}}"#.as_slice(),
        ] {
            let directory = tempfile::tempdir().unwrap();
            let cause = run_bytes(
                directory.path(),
                bytes,
                CommandRunLimits::default(),
                &RequestOverrides::default(),
            )
            .expect_err("the repeated key must be refused");
            assert_eq!(cause.code(), Code::InvalidRequest);
            assert!(cause.to_string().contains("duplicate object key"), "{cause}");
            assert_eq!(directory.path().read_dir().unwrap().count(), 0);
        }
    }

    /// An unknown envelope member cannot disappear during export conversion.
    #[test]
    #[trace("TC-104")]
    fn unknown_envelope_member_refuses_before_export_selection() {
        let cause =
            admitted_document(br#"{"format":"native-run/1","request":{"export":{}},"extra":true}"#)
                .expect_err("closed envelope");
        assert_eq!(cause.code(), Code::InvalidRequest);
        assert!(cause.to_string().contains("extra"), "{cause}");
    }

    /// The ordinary mapper refusal and its lifecycle diagnostic carry the
    /// same catalog capability and validate against the closed schema.
    #[test]
    #[trace("FR-286")]
    fn ordinary_unlowered_refusals_retain_the_catalog_payload() {
        let schema_value: Value =
            serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1).unwrap();
        let schema = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .compile(&schema_value)
            .unwrap();
        for (profile, family) in [
            ("filament.output.tla2/v1", "tla"),
            ("filament.output.lean4/v1", "lean"),
        ] {
            let request = request::read(
                &json!({"profile": profile, "obligations": ["Low"]}),
                &fsl_replay::spine::ExportLimits::default(),
            )
            .unwrap();
            let mapped = Mapped::Assembled {
                text: String::new(),
                name_map: Vec::new(),
                records: Vec::new(),
                unlowered: Some(Unlowered {
                    obligation: "Low".to_owned(),
                    construct: "temporal/formula".to_owned(),
                    detail: String::new(),
                    node: "fixture-node".to_owned(),
                    locus: Value::Null,
                    fault: false,
                }),
                work: 0,
                regions_written: 0,
            };
            let result = finish(
                &request,
                &mapped,
                &Program {
                    identity: "fixture".to_owned(),
                    version: "1".to_owned(),
                },
                None,
            )
            .unwrap()
            .unwrap();
            assert_eq!(result.exit_code, 21);
            let document = serde_json::to_value(result.outcome.unwrap()).unwrap();
            assert!(schema.is_valid(&document), "{document}");
            let capability = format!("export:{family}:temporal/formula");
            assert_eq!(
                document["result"]["export"]["refusal"],
                json!({
                    "code": "unimplemented_capability", "cause": "unimplemented-meaning",
                    "capability": capability, "target": family, "construct": "temporal/formula",
                    "node": "fixture-node", "locus": null,
                })
            );
            assert_eq!(
                document["diagnostics"][0]["details"]["capability"],
                capability
            );
            let mut unknown = document.clone();
            unknown["diagnostics"][0]["details"]["unrecognized"] = json!(true);
            assert!(
                !schema.is_valid(&unknown),
                "diagnostic details must remain closed"
            );
        }
    }

    /// FSpec FR-817-AC-17: a package the run compiled but admission refuses
    /// stops the export with the refusal's own code, cause and pointer and
    /// that code's exit, never as an `ExportMapper` failure (exit 30).
    #[test]
    #[trace("FSpec-TC-2040", "FSpec-FR-817-AC-17")]
    fn an_admission_refusal_keeps_its_own_code_cause_and_exit() {
        for (code, exit) in [
            (Code::InvalidPackage, 20),
            (Code::ResourceExhausted, 22),
            (Code::MissingImport, 20),
        ] {
            let cause = admission_cause(fsl_package::PackageAdmissionRefusal {
                limit: None,
                code,
                cause: Some(filament_contract_model::CheckedPackageRefusalCause::InvalidValue),
                pointer: Some("/claim_names/2".to_owned()),
                identity: None,
                reader_failure: None,
            });
            assert_eq!(cause.code(), code);
            let message = cause.to_string();
            assert!(message.contains("invalid-value"), "{message}");
            assert!(message.contains("/claim_names/2"), "{message}");
            let error = RunError::new(cause, crate::Sources::default());
            assert_eq!(error.category().exit_code(), exit, "{code:?}");
            assert_ne!(error.category().exit_code(), 30);
        }
    }
}
