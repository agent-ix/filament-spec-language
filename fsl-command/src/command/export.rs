// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1015 (FSpec FR-817): a `native-run/1` request's `export` member asks for
//! a TLA+ or Lean text of the program's checked package. This module reads the
//! member, compiles the program, runs the mapper, writes the
//! `filament.export-outcome/v1` document and, when a file is named and a
//! package was assembled, the target file.

mod evidence;
mod request;

use super::analyze::deadline::{DeadlineCheckpoint, RouteDeadline};
use super::{
    check_sources, intake_with_bytes, output::NativeResult, output_file, wire, ExportSelection,
    FileCounts, RequestOverrides, Result, RunCause, RunLimits, RunResult,
};
use filament_semantic_value::catalog::Category;
use fsl_export::evidence::{Assembled, InitialSnapshot, ReplayDerivation};
use fsl_export::outcome::AdmittedObserver;
#[cfg(test)]
use fsl_export::Unlowered;
use fsl_export::{MapSelection, Mapped};
use fsl_replay::{OutcomeDocument, OutcomeStage};
use ix_trace_rs::implements;
use request::Request;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

/// The facts of the compiled program the outcome's `package` member names.
struct Program {
    identity: String,
    version: String,
}

fn producer_error(
    error: fsl_export::ExportError,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> RunCause {
    match error {
        fsl_export::ExportError::Stopped(stop) => {
            super::stop_cause(stop, |stop| exec.stop_record(stop))
        }
        fsl_export::ExportError::Mapper { construct, reason } => {
            RunCause::ExportMapper { construct, reason }
        }
        fsl_export::ExportError::Request {
            path,
            cause,
            reason,
        } => RunCause::ExportRequest {
            path,
            cause,
            reason,
        },
    }
}

/// Run the request at `directory`/`bytes` when it carries an `export` member.
///
/// # Errors
///
/// A refusal of the request, of its program, or a mapper failure.
pub(super) fn run_bytes(
    directory: &Path,
    bytes: &[u8],
    limits: RunLimits,
    overrides: &RequestOverrides<'_>,
    cancel: &filament_exact::Cancel,
    deadline: &RouteDeadline<'_>,
) -> Result<Option<RunResult>> {
    let document = admitted_document(bytes)?;
    run_document(
        directory, bytes, document, limits, overrides, cancel, deadline,
    )
}

/// Execute an explicit export selection from the same bounded raw bytes.
pub(super) fn run_selected_bytes(
    directory: &Path,
    bytes: &[u8],
    selection: ExportSelection,
    limits: RunLimits,
    overrides: &RequestOverrides<'_>,
    cancel: &filament_exact::Cancel,
    deadline: &RouteDeadline<'_>,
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
    if let Some(result) = run_document(
        directory, bytes, document, limits, overrides, cancel, deadline,
    )? {
        return Ok(result);
    }
    // No `export` member to run: the request's own reader names its defect.
    let compile = request_without_export(
        bytes,
        fsl_foundation::wire_format::WireFormat::CompileRequest,
    )?;
    let _: wire::CompileRequest = super::request(&compile)
        .map_err(|cause| super::request_shape::export_reader_refusal(selection, cause))?;
    Err(RunCause::ClauseRequest {
        member: "/request".to_owned(),
        reason: "expected an object".to_owned(),
    })
}

fn run_document(
    directory: &Path,
    bytes: &[u8],
    document: fsl_foundation::unique_json::Deep,
    limits: RunLimits,
    overrides: &RequestOverrides<'_>,
    cancel: &filament_exact::Cancel,
    deadline: &RouteDeadline<'_>,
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
        super::poll_cancel(cancel)?;
        let result = evidence::run(directory, bytes, member, limits, overrides, cancel)?;
        deadline.commit_at(DeadlineCheckpoint::RunPublication);
        super::poll_cancel(cancel)?;
        return Ok(Some(result));
    }
    let Some(member) = body.get("export") else {
        return Ok(None);
    };
    super::poll_cancel(cancel)?;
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
        let package_request: wire::Request =
            super::request(&package_request_bytes).map_err(|cause| {
                super::request_shape::export_reader_refusal(ExportSelection::Ordinary, cause)
            })?;
        super::package_run::validate_request(&package_request)?;
        let Some(package) = package_request.package.as_ref() else {
            return Err(RunCause::ExportRequest {
                path: "/request/package".to_owned(),
                cause: "wrong-value-kind",
                reason: "the package selection is not an object".to_owned(),
            });
        };
        // FR-1015: the observer is admitted once the request is, and before
        // the package is read, mapped or metered.
        let observer = match admitted_observer(&request, output.as_deref(), cancel, Some(deadline))?
        {
            Ok(observer) => observer,
            Err(refused) => return Ok(Some(*refused)),
        };
        let (admitted, intake) = super::package_run::admit_files_retaining_intake(
            directory,
            &package_request,
            package,
            limits.dependent_bytes,
            request.initial.as_deref().as_slice(),
            &overrides.spine_limits(),
            None,
            cancel,
        )?;
        super::poll_cancel(cancel)?;
        let exec = intake.exec();
        let exporter = fsl_replay_spine::route::route_ctx(
            intake.bounds(),
            filament_eval::StorageLimits {
                pending_bytes: 0,
                builder_bytes: intake.storage().bound(),
            },
        );
        let clauses = fsl_export::package_clauses(&admitted.package, &exporter)
            .map_err(|error| producer_error(error, &exec))?;
        let models = admitted
            .models
            .iter()
            .map(|model| model.text().as_bytes().to_vec())
            .collect::<Vec<_>>();
        let initial = admitted
            .observations
            .first()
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
        let mapped = fsl_export::map_package(
            &admitted.package,
            &exporter,
            &program.identity,
            &clauses,
            &models,
            initial.as_ref(),
            &MapSelection::new(
                request.target,
                &request.obligations,
                &request.protocols,
                !request.universes.is_empty(),
            ),
            &request.limits.effective(),
        )
        .map_err(|error| producer_error(error, &exec))?;
        return finish(
            &request,
            &mapped,
            &program,
            observer.as_ref(),
            output.as_deref(),
            &exec,
            Some(deadline),
        );
    }
    let compile = request_without_export(
        bytes,
        fsl_foundation::wire_format::WireFormat::CompileRequest,
    )?;
    let compile: wire::CompileRequest = super::request(&compile).map_err(|cause| {
        super::request_shape::export_reader_refusal(ExportSelection::Ordinary, cause)
    })?;
    admit_compile(&compile)?;
    let observer = match admitted_observer(&request, output.as_deref(), cancel, Some(deadline))? {
        Ok(observer) => observer,
        Err(refused) => return Ok(Some(*refused)),
    };
    let compiled = compile_and_map(directory, &compile, &request, limits, overrides, cancel)?;
    finish(
        &request,
        &compiled.mapped,
        &compiled.program,
        observer.as_ref(),
        output.as_deref(),
        &compiled.intake.exec(),
        Some(deadline),
    )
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
pub(super) fn admitted_document(bytes: &[u8]) -> Result<fsl_foundation::unique_json::Deep> {
    let document =
        fsl_foundation::unique_json::read(bytes).map_err(|error| RunCause::ClauseRequest {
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

/// The path the outcome's `output` member names: the member's spelling, else
/// the caller's path.
fn output_name(request: &Request, output: Option<&Path>) -> Option<String> {
    request
        .output
        .clone()
        .or_else(|| output.map(|path| path.display().to_string()))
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

/// The request-level checks of an export's compile request: one program
/// source and no extraction. They precede the observer's admission
/// (FR-1015) and every file read.
fn admit_compile(compile: &wire::CompileRequest) -> Result<()> {
    if compile.program.extraction {
        return Err(RunCause::ExtractionRequiresRun);
    }
    if compile.program.sources.len() != 1 {
        return Err(RunCause::ClauseRequest {
            member: "program".to_owned(),
            reason: "an export names one program source".to_owned(),
        });
    }
    Ok(())
}

#[implements("FR-255-AC-51")]
#[implements("FR-660-AC-10")]
/// Compile the export's program and map it; the caller has run
/// [`admit_compile`].
fn compile_and_map<'a>(
    directory: &'a Path,
    compile: &wire::CompileRequest,
    request: &Request,
    limits: RunLimits,
    overrides: &RequestOverrides<'_>,
    cancel: &filament_exact::Cancel,
) -> Result<CompiledExport<'a>> {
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
    let mut intake =
        intake_with_bytes(directory, counts, limits.dependent_bytes)?.with_cancel(cancel);
    let selection = compile
        .program
        .sources
        .first()
        .ok_or_else(|| RunCause::ClauseRequest {
            member: "program".to_owned(),
            reason: "an export names one program source".to_owned(),
        })?;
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
            Ok(InitialSnapshot::new(
                document,
                supplied.reference,
                snapshots,
            ))
        })
        .transpose()?;
    let spine_limits = overrides.spine_limits();
    let effective = request.limits.effective();
    let mapped = check_sources(
        compile,
        None,
        &mut intake,
        std::slice::from_ref(&source),
        false,
        spine_limits,
        None,
        None,
        super::SourceClockSelections::Complete,
        |intake,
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
            let result = fsl_replay::spine::package_with_temporal_selections(
                &checked,
                selections,
                spine_limits.package,
                cancel,
            );
            let emitted = result.map_err(failure)?.into_value();
            let mut evidence = fsl_package::checked_package_evidence(
                &packages,
                &std::collections::BTreeMap::new(),
            )
            .map_err(admission_cause)?;
            super::handoff::supply_extension_definitions(&mut evidence, definition_catalog)
                .map_err(super::handoff::AdmissionFailure::for_run)?;
            let mut budget = spine_limits.imports.native_join_budget(intake.bounds());
            let admitted = fsl_package::admit_checked_package_with_catalog(
                emitted.package().bytes(),
                &evidence,
                definition_catalog,
                overrides.spine_limits().imports,
                &mut budget,
            )
            .map_err(admission_cause)?;
            let selection = MapSelection::new(
                request.target,
                &request.obligations,
                &request.protocols,
                !request.universes.is_empty(),
            );
            let exec = intake.exec();
            let exporter = fsl_replay_spine::route::route_ctx(
                intake.bounds(),
                filament_eval::StorageLimits {
                    pending_bytes: 0,
                    builder_bytes: intake.storage().bound(),
                },
            );
            fsl_export::produce_compiled_source_export(
                intake.bounds().cancel().clone(),
                *intake.bounds().limits(),
                &exporter,
                checked,
                packages,
                initial,
                spine_limits,
                program.identity.clone(),
                &admitted,
                source.source().text(),
                &source.source().identity().authority,
                &models,
                &selection,
                &effective,
            )
            .map_err(|error| producer_error(error, &exec))
        },
    )?;
    let (mapped, derivation) = mapped;
    Ok(CompiledExport {
        mapped,
        program,
        replay: derivation,
        intake,
    })
}

/// The source mapping and its route context, retained through publication.
struct CompiledExport<'a> {
    mapped: Mapped,
    program: Program,
    replay: ReplayDerivation,
    intake: super::Intake<'a>,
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
    limits: RunLimits,
    overrides: &RequestOverrides<'_>,
    cancel: &filament_exact::Cancel,
) -> Result<Rederived> {
    let compile = request_without_export(
        bytes,
        fsl_foundation::wire_format::WireFormat::CompileRequest,
    )?;
    let compile: wire::CompileRequest = super::request(&compile)?;
    admit_compile(&compile)?;
    let observer = match admitted_observer(request, None, cancel, None)? {
        Ok(observer) => observer,
        Err(refused) => return Ok(Rederived::Outcome(refused)),
    };
    let CompiledExport {
        mapped,
        program,
        replay,
        intake,
    } = compile_and_map(directory, &compile, request, limits, overrides, cancel)?;
    let Some(result) = finish(
        request,
        &mapped,
        &program,
        observer.as_ref(),
        None,
        &intake.exec(),
        None,
    )?
    else {
        return Err(RunCause::ExportMapper {
            construct: "export_evidence".to_owned(),
            reason: "the export wrote no outcome".to_owned(),
        });
    };
    match &mapped {
        Mapped::Assembled { records, .. } if result.exit_code == Category::Success.exit_code() => {
            Ok(Rederived::Assembled(Box::new(Assembled::new(
                result.value.as_value()["export"].clone(),
                records.clone(),
                replay,
            ))))
        }
        _ => Ok(Rederived::Outcome(Box::new(result))),
    }
}

fn finish(
    request: &Request,
    mapped: &Mapped,
    program: &Program,
    observer: Option<&AdmittedObserver>,
    output: Option<&Path>,
    exec: &fsl_foundation::exec::Exec<'_>,
    deadline: Option<&RouteDeadline<'_>>,
) -> Result<Option<RunResult>> {
    let application = fsl_replay::Application::BUILD;
    let composed = fsl_export::outcome::compose(
        mapped,
        &fsl_export::outcome::OutcomeMetadata::new(
            request.target,
            request.floor,
            request.limits.effective(),
            &program.identity,
            &program.version,
            application.name,
            application.version,
        ),
        observer,
        &request.obligations,
    )
    .map_err(|error| producer_error(error, exec))?;
    written(
        request,
        Some(mapped),
        composed,
        output,
        exec.bounds().cancel(),
        deadline,
    )
    .map(Some)
}

/// Admit the export's observer before anything is compiled, mapped or
/// metered (FR-1015): `Err` holds the finished refusal.
fn admitted_observer(
    request: &Request,
    output: Option<&Path>,
    cancel: &filament_exact::Cancel,
    deadline: Option<&RouteDeadline<'_>>,
) -> Result<std::result::Result<Option<AdmittedObserver>, Box<RunResult>>> {
    let admitted = fsl_export::outcome::admit_observer_with_cancel(
        request.target,
        request.observer.as_deref(),
        cancel,
    );
    super::poll_cancel(cancel)?;
    match admitted {
        Ok(observer) => Ok(Ok(observer)),
        Err(refused) => Ok(Err(Box::new(written(
            request, None, *refused, output, cancel, deadline,
        )?))),
    }
}

/// Write a composed export outcome: the target file only for an assembled,
/// successful mapping, and the outcome document.
#[ix_trace_rs::string_edge]
fn written(
    request: &Request,
    mapped: Option<&Mapped>,
    composed: fsl_export::outcome::ComposedOutcome,
    output: Option<&Path>,
    cancel: &filament_exact::Cancel,
    deadline: Option<&RouteDeadline<'_>>,
) -> Result<RunResult> {
    if let Some(deadline) = deadline {
        deadline.poll();
    }
    super::poll_cancel(cancel)?;
    let (mut export, category, output_bytes, unsupported_observer, diagnostic) =
        composed.into_parts();
    let mut file_committed = false;
    if let (Some(Mapped::Assembled { text, .. }), Category::Success) = (mapped, category) {
        if let Some(path) = output {
            output_file::write_new_file_cancellable(
                path,
                text.as_bytes(),
                cancel,
                &|| {
                    if let Some(deadline) = deadline {
                        deadline.poll_at(DeadlineCheckpoint::FileStaging);
                    }
                },
                &|| {
                    if let Some(deadline) = deadline {
                        deadline.commit_at(DeadlineCheckpoint::RunPublication);
                    }
                },
            )
            .map_err(|cause| match cause {
                RunCause::Io { path, error } => RunCause::ExportOutput { path, error },
                other => other,
            })?;
            file_committed = true;
        } else {
            super::poll_cancel(cancel)?;
        }
    }
    if let Some(named) = output_name(request, output) {
        export["output"] = json!({"path": named, "bytes_written": output_bytes});
    }
    let mut document = OutcomeDocument::new(
        fsl_replay::Operation::Export,
        (!unsupported_observer).then_some(OutcomeStage::S4),
        category,
    )
    .with_export(export.clone());
    if let Some(diagnostic) = diagnostic {
        let (cause, category, message, details) = diagnostic.into_parts();
        let details = details.and_then(|details| details.as_object().cloned());
        document = document.with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
            cause, category, None, message,
        )
        .with_details(details)]);
    }
    let result = RunResult {
        exit_code: category.exit_code(),
        value: NativeResult::export_document(json!({"export": export})),
        outcome: Some(document),
        requirements: None,
        sources: crate::Sources::default(),
    };
    if !file_committed {
        // A re-derivation for evidence is intermediate work. Its caller's
        // original route remains active through evidence settlement.
        if let Some(deadline) = deadline {
            deadline.commit_at(DeadlineCheckpoint::RunPublication);
        }
        super::poll_cancel(cancel)?;
    }
    Ok(result)
}

/// The cause of an admission refusal of the compiled package: the refusal's
/// own catalogued code, typed cause and pointer, and the identity at fault.
fn admission_cause(refusal: fsl_package::PackageAdmissionRefusal) -> RunCause {
    use filament_exact::{CancelCause, PhysicalStop, Stop};
    match refusal.reader_failure.as_deref() {
        Some(fsl_package::PackageAdmissionReaderFailure::Stopped(Stop::Physical(
            PhysicalStop::Allocation { requested_bytes },
        ))) => {
            return RunCause::AnalyzePackage {
                code: fsl_foundation::Code::RuntimeInvariant,
                cause: None,
                pointer: None,
                message: format!(
                    "host allocation failed while reading the package: requested {requested_bytes} bytes"
                ),
            };
        }
        // The caller's cancellation stopped the read: the run's stop, with
        // its cause.
        Some(fsl_package::PackageAdmissionReaderFailure::Stopped(Stop::Cancelled { cause })) => {
            let cause = match cause {
                CancelCause::Requested => "requested",
                CancelCause::Deadline => "deadline",
            };
            return RunCause::AnalyzePackage {
                code: fsl_foundation::Code::Cancelled,
                cause: Some(cause.to_owned()),
                pointer: None,
                message: format!("the package the run compiled was not read: cancelled/{cause}"),
            };
        }
        _ => {}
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
            let cancel = filament_exact::Cancel::new();
            let deadline = RouteDeadline::start(&cancel, std::time::Duration::from_secs(30));
            let cause = run_bytes(
                directory.path(),
                bytes,
                RunLimits::default(),
                &RequestOverrides::default(),
                &cancel,
                &deadline,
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
                unlowered: Some(Unlowered::new(
                    "Low".to_owned(),
                    "temporal/formula".to_owned(),
                    String::new(),
                    "fixture-node".to_owned(),
                    Value::Null,
                    false,
                )),
                projected_nodes: 0,
                regions_written: 0,
            };
            let context = fsl_replay_base::test_support::FixtureContext::new();
            let result = finish(
                &request,
                &mapped,
                &Program {
                    identity: "fixture".to_owned(),
                    version: "1".to_owned(),
                },
                None,
                None,
                &context.exec(),
                None,
            )
            .unwrap()
            .unwrap();
            assert_eq!(result.exit_code, 21);
            let document =
                crate::outcome_format::outcome_document_value(&result.outcome.unwrap()).unwrap();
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
            let error = RunError::new(
                fsl_replay::Operation::Export,
                cause,
                crate::Sources::default(),
            );
            assert_eq!(error.category().exit_code(), exit, "{code:?}");
            assert_ne!(error.category().exit_code(), 30);
        }
    }
}
