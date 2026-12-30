// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local orchestration for the `1-draft` spine compiler and runner.

mod analyze;
mod cause;
mod clause;
pub mod corpus_replay;
mod dependency_manifest;
mod execution;
mod export;
mod flow;
mod generate;
mod handoff;
mod hybrid_plan_synthesis;
mod intake_options;
mod items;
pub mod limits;
mod model_based_test;
pub mod monitor;
mod output;
mod output_file;
pub(crate) use output_file::rename_noreplace;
mod overrides;
mod package_run;
pub mod plan;
mod prove;
mod recording_read_helpers;
mod relationships;
mod request_shape;
mod runtime_sources;
pub use package_run::PreparedPackageRun;
pub mod plan_request;
mod plan_synthesis;
mod replay;
mod requirements;
mod settle;
#[cfg(test)]
mod stop_details_tests;
mod synthesis;
mod version_op;
pub use version_op::{version, VersionOutput, VersionRefusal, VersionRequest};
mod tl;
mod transfer;
mod wire;

pub use analyze::{
    analyze, analyze_with_limits, analyze_with_providers, analyze_with_providers_and_limits,
    prepare_analyze, prepare_protocol_replay, with_analyze_execution,
    with_analyze_execution_observing_phases, AnalyzeCompute, AnalyzeExecution, AnalyzeFacts,
    AnalyzeFinishError, AnalyzeInput, AnalyzeMeaningError, AnalyzeReadContext, AnalyzeReadError,
    AnalyzeReadLimits, AnalyzeValue, PreparedAnalyze, PreparedProtocolReplay,
};
pub use flow::{analyze_flow_report, FlowAnalyzeError};
pub use fsl_analyze::analyze::{
    AnalyzePhase, AnalyzePhaseObservation, AnalyzePhaseObserver, AnalyzeRouteObservation,
    AnalyzeRouteObserver, AnalyzeRouteStage,
};
pub use fsl_replay::spine::RouteResult;
pub use generate::api::*;
pub use limits::{
    CommandLimits, LimitedOperation, MonitorPreparationLimits, OperationMismatch, PreparationBound,
    PreparationRefusal, SettingUnavailable,
};
pub use monitor::{
    monitor, monitor_with_target_preparer, MonitorEvent, MonitorPreparation, MonitorProviders,
    MonitorSummary, TargetPreparer,
};
pub use output::NativeResult;
pub use overrides::{accepted_settings, RunRoute};
pub use prove::{
    prove, prove_with_admission_observer, prove_with_limits, prove_with_providers,
    prove_with_providers_and_limits, prove_with_providers_and_limits_and_certification,
    ProveAdmission, ProveMember, ProveResult, ProveRunControls,
};
#[doc(hidden)]
pub use prove::{
    AcknowledgedRecovery, AdmittedRecovery, EncodedRecovery, OpenedProve, RecoveredProof, RecoveryBinding,
    RecoveryCommitment, RecoveryLimits, RecoveryRefusal, RecoveryRequest, VerifiedProof,
};
pub use replay::{replay_with_limits, replay_with_limits_and_cancel};
#[doc(hidden)]
pub use prove::{
    verify_native_prove_terminal, NativeProofError, NativeProofTerminal, NativeTerminalCommitment,
    ProofProjectionLimit, VerifiedNativeProof,
};
pub use request_shape::{request_example, RequestExampleError};
pub use wire::{
    model_based_test_result, read_model_based_test_result, read_refinement_transfer_result,
    refinement_transfer_result, ModelBasedTestDocument, ModelBasedTestResultRecord,
    RefinementTransferDocument, RefinementTransferRecord,
};

use crate::formal_source::FormalSource;
use filament_contract_model as ir;
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::provider::ProviderOptions;
use fsl_foundation::serde_object::Object;
use fsl_foundation::wire_format::WireFormat;
use fsl_foundation::{Code, Diagnostic, Source};

/// The label of a model unit accepted by `fsl run`.
const MODEL_UNIT_FORMAT: &str = WireFormat::ModelUnit.as_str();
use fsl_replay::spine::{
    request_available_package_selections, request_check_selections, request_package_selections,
    SpineLimits,
};
use fsl_replay::CertificationPolicy;
use fsl_semantics::model::domain_package::DOMAIN_PACKAGE_PROFILE;
use ix_trace_rs::implements;
use recording_read_helpers::{
    finish_recording_acquisition_headers, kernel_record, kernel_stop_details, recording_read_details,
};
use settle::Settle;
use std::{
    fs::File,
    io::{self, Read},
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, RunCause>;
const REQUEST_BYTES: usize = 1_048_576;
const TOTAL_BYTES: usize = 8_388_608;
/// Published default of `dependent_bytes` (FR-026).
const DEPENDENT_BYTES: usize = 268_435_456;
const FILES: usize = 64;

fn request_integer_division(
    value: Option<serde_json::Value>,
) -> Result<Option<fsl_replay::AdmittedIntegerDivision>> {
    read_integer_division(value.as_ref(), "integer_division")
}

/// FR-027: the request's `call_site`, an object of exactly `kind`
/// `"imported-function"`, `library` (a library identity) and `function` (a
/// function identifier). Anything else, and a program that is an FR-480 array
/// of units, refuses `invalid-request` naming `call_site`.
#[ix_trace_rs::string_edge]
fn request_call_site(
    value: Option<&serde_json::Value>,
    program_sources: usize,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    stop_cause: impl FnOnce(filament_exact::Stop) -> RunCause,
) -> Result<Option<fsl_replay::ImportedFunctionName>> {
    let Some(value) = value else {
        return Ok(None);
    };
    let refuse = |reason: &str| RunCause::ClauseRequest {
        member: "call_site".to_owned(),
        reason: reason.to_owned(),
    };
    let serde_json::Value::Object(members) = value else {
        return Err(refuse("must be an object"));
    };
    if let Some(extra) = members
        .keys()
        .find(|name| !matches!(name.as_str(), "kind" | "library" | "function"))
    {
        return Err(refuse(&format!("has the unknown member {extra}")));
    }
    let text = |name: &str| match members.get(name) {
        Some(serde_json::Value::String(text)) => Ok(text.as_str()),
        Some(_) => Err(refuse(&format!("member {name} must be a string"))),
        None => Err(refuse(&format!("lacks the member {name}"))),
    };
    let kind = text("kind")?;
    let library = text("library")?;
    let function = text("function")?;
    if kind != "imported-function" {
        return Err(refuse("kind must be `imported-function`"));
    }
    let library = (!library.is_empty())
        .then(|| fsl_semantics::library::LibraryName::new(library).ok())
        .flatten()
        .ok_or_else(|| refuse("library must be a library identity"))?;
    let function = match crate::bounded::identifier(function.to_owned(), bounds, storage) {
        Ok(function) => function,
        // Text that spells no identifier is the request's error, not a stop.
        Err(filament_exact::Stop::Semantic(_)) => {
            return Err(refuse("function must be a function identifier"))
        }
        Err(stop) => return Err(stop_cause(stop)),
    };
    if program_sources > 1 {
        return Err(refuse("is not supported for an array of program units"));
    }
    Ok(Some(fsl_replay::ImportedFunctionName { library, function }))
}

/// Caller byte ceilings for one command invocation (FR-312, FR-869).
#[derive(Clone, Copy, Debug)]
pub struct RunLimits {
    /// Maximum bytes in the request file.
    pub request_bytes: usize,
    /// Maximum aggregate bytes in selected dependent files.
    pub dependent_bytes: usize,
    /// A caller's optional shorter per-call time allowance in milliseconds.
    /// Absence inherits the finite `evaluation.deadline_ms` setting.
    pub deadline_ms: Option<u64>,
}

impl Default for RunLimits {
    fn default() -> Self {
        Self {
            request_bytes: REQUEST_BYTES,
            dependent_bytes: DEPENDENT_BYTES,
            deadline_ms: None,
        }
    }
}

impl RunLimits {
    fn deadline_ms(self, inherited: u64) -> u64 {
        self.deadline_ms
            .map_or(inherited, |given| given.min(inherited))
    }
}

/// Selected file category charged by command preflight.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum FileCategory {
    /// Native program source.
    Program,
    /// Rule-model sources.
    Model,
    /// Clause observation artifacts.
    Observation,
    /// Extension definition documents.
    Extension,
}

impl FileCategory {
    /// Stable category spelling in command intake diagnostics.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Program => "programs",
            Self::Model => "models",
            Self::Observation => "observations",
            Self::Extension => "extensions",
        }
    }
}

#[derive(Clone, Copy, Default)]
struct FileCounts {
    programs: usize,
    models: usize,
    observations: usize,
    extensions: usize,
}

/// Command intake ceiling that stopped selected-file processing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum IntakeLimitKind {
    /// Per-file or remaining aggregate byte ceiling.
    FileBytes,
    /// A request file exceeded its caller's configured ceiling.
    RequestBytes {
        /// The caller's effective request byte ceiling.
        maximum: usize,
    },
    /// A command without caller-configurable request limits exceeded its fixed ceiling.
    FixedRequestBytes {
        /// The effective request byte ceiling.
        maximum: usize,
    },
    /// Dependent files exceeded their aggregate configured ceiling.
    DependentBytes {
        /// The caller's effective aggregate dependent byte ceiling.
        maximum: usize,
    },
    /// A compile request exceeded the fixed aggregate dependent-file ceiling.
    FixedDependentBytes {
        /// The effective aggregate dependent byte ceiling.
        maximum: usize,
    },
    /// Total selected file count.
    SelectedFiles {
        /// Group that could not be charged.
        category: FileCategory,
        /// Files requested by the group.
        requested: usize,
        /// Remaining slots before this group.
        remaining: usize,
        /// Effective total file ceiling.
        maximum: usize,
    },
}

impl IntakeLimitKind {
    /// Stable field spelling in command results.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::FileBytes => "file bytes",
            Self::RequestBytes { .. } | Self::FixedRequestBytes { .. } => "request_bytes",
            Self::DependentBytes { .. } | Self::FixedDependentBytes { .. } => "dependent_bytes",
            Self::SelectedFiles { .. } => "selected files",
        }
    }
}

impl std::fmt::Display for IntakeLimitKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// JSON result of the local command, distinct from a portable evidence envelope.
#[derive(Debug)]
pub struct RunResult {
    /// FR-285's exit code of the outcome's category, or the most severe
    /// item code of a multi-item outcome.
    pub exit_code: u8,
    /// Structured `native-run-result/2` or current spine call observations.
    pub value: NativeResult,
    /// The typed FR-286 lifecycle outcome when the command retains it.
    pub outcome: Option<fsl_replay::OutcomeDocument>,
    /// FR-963: the settled requirement items of a call that carried
    /// `requirements`; `None` exactly when it carried none.
    pub requirements: Option<RequirementResults>,
    sources: crate::Sources,
}

impl RunResult {
    /// Sources admitted while producing this run outcome (FR-865).
    pub fn sources(&self) -> &crate::Sources {
        &self.sources
    }

    /// Consume the run for presentation, moving its document if it is owned
    /// exclusively and preserving the admitted sources for diagnostics.
    pub fn into_document_and_sources(self) -> (serde_json::Value, crate::Sources) {
        (self.value.into_value(), self.sources)
    }
}

/// The settled requirement items of a run call (FR-963), one record per
/// item of the call in FR-395's package order.
#[derive(Debug)]
pub struct RequirementResults {
    /// One terminal record per item, in package order.
    pub records: Vec<fsl_replay::TerminalRecord>,
    /// Exactly one reproduced counterexample per `refuted` record.
    pub counterexamples: Vec<fsl_analyze::analyze::ItemCounterexample>,
    /// FR-635's sorted `{backend, tool}` list of every backend the items
    /// were negotiated against: the document's `registry` member.
    pub registry: Vec<fsl_analyze::analyze::document::RegistryEntry>,
}

/// The settled requirement records retained by a call stopped before its
/// value was published. The call's failure remains the existing spine refusal.
#[derive(Debug)]
pub struct CancelledCallRequirements {
    refusal: fsl_replay::spine::RunRefusal,
    results: RequirementResults,
    entries: Vec<serde_json::Value>,
    registry: serde_json::Value,
    category: filament_semantic_value::catalog::Category,
}

/// Successful compilation with the core's document and exact emitted bytes.
pub struct CompileOutcome {
    artifact: CompileArtifact,
    document: fsl_replay::OutcomeDocument,
    handoff_compiled: Option<crate::package_inputs::EmittedPackageInputs>,
    handoff_temporal_selections: Vec<crate::package_inputs::ClockSelection>,
    handoff_extension_catalog: Option<fsl_semantics::library::bundle::DefinitionCatalog>,
    sources: crate::Sources,
}

/// The compilation artifact is either an encoded checked package or a native
/// model unit. Keeping the artifact lets callers share its owned bytes.
enum CompileArtifact {
    Package(fsl_package_base::EmittedPackage),
    ModelUnit(fsl_model_intake::CompiledModelUnit),
}

impl CompileArtifact {
    fn bytes(&self) -> &[u8] {
        match self {
            Self::Package(package) => package.bytes(),
            Self::ModelUnit(unit) => unit.bytes(),
        }
    }
}

/// Caller-selected model/library files and stage ceilings for `check` (FR-866).
#[derive(Clone, Debug)]
pub struct CheckInputs {
    /// Model selections in command-line order.
    pub models: Vec<(String, PathBuf)>,
    /// Library selections in command-line order.
    pub libraries: Vec<(String, PathBuf)>,
    /// Request-supplied extension definition documents for `check`.
    pub extensions: Vec<CheckExtensionInput>,
    /// Optional caller-admitted integer-division law.
    pub integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    /// Check-stage limits.
    pub limits: fsl_replay::spine::SpineLimits,
    /// Finite time allowance measured from check intake, in milliseconds.
    pub deadline_ms: u64,
    /// Aggregate ceiling for the selected model, library and extension definition
    /// files; the checked source is bounded by `s1.input_bytes`, not this.
    pub dependent_bytes: usize,
}

impl Default for CheckInputs {
    fn default() -> Self {
        Self {
            models: Vec::new(),
            libraries: Vec::new(),
            extensions: Vec::new(),
            integer_division: None,
            limits: fsl_replay::spine::SpineLimits::default(),
            deadline_ms: analyze::deadline::DEFAULT_DEADLINE_MS,
            dependent_bytes: DEPENDENT_BYTES,
        }
    }
}

/// One extension definition selected by the source-only `check` API.
#[derive(Clone, Debug)]
pub struct CheckExtensionInput {
    /// Definition authority.
    pub authority: String,
    /// Definition identity.
    pub identity: String,
    /// Definition document path, resolved from the current directory.
    pub file: PathBuf,
    /// Exact dependency authority and identity pairs.
    pub depends_on: Vec<(String, String)>,
    /// Complete-V1 capabilities declared by this definition.
    pub capabilities: Vec<String>,
}

/// Check document and the source values admitted while producing it (FR-865, FR-866).
#[derive(Debug)]
pub struct CheckOutcome {
    document: fsl_replay::OutcomeDocument,
    sources: crate::Sources,
}

impl CheckOutcome {
    /// The FR-286 check outcome document.
    pub fn document(&self) -> &fsl_replay::OutcomeDocument {
        &self.document
    }

    /// Sources admitted while producing this check outcome (FR-865).
    pub fn sources(&self) -> &crate::Sources {
        &self.sources
    }
}

/// Check one source against the model and library files it selects (FR-866).
/// Dependent documents (models, libraries, extensions) are charged to
/// `dependent_bytes`; the checked source is read under the fixed intake ceiling
/// and bounded by `s1.input_bytes` at parse, as in compile.
#[implements("FR-287-AC-15")]
pub fn check_outcome(source_path: &Path, inputs: &CheckInputs) -> CheckOutcome {
    check_outcome_with_source(
        source_path,
        inputs,
        None,
        &std::collections::BTreeMap::new(),
        &filament_exact::Cancel::new(),
    )
}

/// Check a disk or in-memory primary source with the existing configured inputs.
/// An overlay replaces a read only for a configured dependency's exact path.
#[implements("FR-866-AC-11")]
pub fn check_outcome_with_source(
    source_path: &Path,
    inputs: &CheckInputs,
    source_bytes: Option<&[u8]>,
    overlays: &std::collections::BTreeMap<PathBuf, Vec<u8>>,
    cancel: &filament_exact::Cancel,
) -> CheckOutcome {
    analyze::deadline::with_route_deadline(
        cancel,
        std::time::Duration::from_millis(inputs.deadline_ms),
        |deadline| {
            let outcome =
                check_outcome_under_deadline(source_path, inputs, source_bytes, overlays, cancel);
            let before = cancel.cause();
            match deadline.commit_at(analyze::deadline::DeadlineCheckpoint::RunPublication) {
                Some(cause)
                    if before.is_none() || outcome.document.category().exit_code() != 22 =>
                {
                    settle_source_check(
                        Err(RunCause::SpineRun(Box::new(
                            fsl_replay::spine::RunRefusal::Cancelled(cause),
                        ))),
                        outcome.sources,
                    )
                }
                _ => outcome,
            }
        },
    )
}

fn check_outcome_under_deadline(
    source_path: &Path,
    inputs: &CheckInputs,
    source_bytes: Option<&[u8]>,
    overlays: &std::collections::BTreeMap<PathBuf, Vec<u8>>,
    cancel: &filament_exact::Cancel,
) -> CheckOutcome {
    let files = CheckFiles {
        source_bytes,
        overlays,
        cancel,
    };
    let (result, sources) = match check_outcome_inner(source_path, inputs, &files) {
        Ok((document, sources)) => (Ok(document), sources),
        Err(failure) => {
            let (cause, sources) = *failure;
            (Err(cause), sources)
        }
    };
    settle_source_check(result, sources)
}

/// Prepare the same configured source intake for one checked position before S3.
#[implements("FSpec-FR-303-AC-4", "FSpec-FR-303-AC-5", "FR-866-AC-11")]
pub fn prepare_check_position(
    source_path: &Path,
    inputs: &CheckInputs,
    source_bytes: &[u8],
    overlays: &std::collections::BTreeMap<PathBuf, Vec<u8>>,
    cancel: &filament_exact::Cancel,
) -> std::result::Result<fsl_replay::spine::PreparedPositionInputs, CheckOutcome> {
    use fsl_replay::spine::{PositionCheckOptions, PreparedPositionInputs};

    let files = CheckFiles {
        source_bytes: Some(source_bytes),
        overlays,
        cancel,
    };
    let mut intake = check_intake(inputs)
        .map_err(|cause| settle_source_check(Err(cause), crate::Sources::default()))?
        .with_cancel(cancel);
    let (source, prepared) = prepare_source_check(source_path, inputs, &files, &mut intake)
        .map_err(|cause| {
            settle_source_check(Err(cause), crate::Sources::from_sources(intake.sources))
        })?;
    let limits = fsl_foundation::budget::OutputAdmissionLimits {
        projected_nodes: package_run::OUTPUT_PROJECTED_NODES,
    };
    Ok(match prepared {
        PreparedSourceCheck::DomainUnit => {
            PreparedPositionInputs::without_view(source.source().clone(), limits, cancel.clone())
        }
        PreparedSourceCheck::Refused(failure) => PreparedPositionInputs::refused(
            source.source().clone(),
            failure,
            limits,
            cancel.clone(),
        ),
        PreparedSourceCheck::Unit {
            parsed,
            models,
            dependencies,
        } => PreparedPositionInputs::admitted(
            parsed,
            models,
            dependencies,
            PositionCheckOptions {
                package_name: package_name(source.source().identity()),
                limits: inputs.limits,
                output_limits: limits,
                bounds: intake.bounds.clone(),
                storage: intake.storage.budget().clone(),
                integer_division: inputs.integer_division,
                execution_points: None,
                temporal_selections: Vec::new(),
            },
        ),
    })
}

fn settle_source_check(
    result: Result<fsl_replay::OutcomeDocument>,
    sources: crate::Sources,
) -> CheckOutcome {
    let document = result.unwrap_or_else(|cause| {
        RunError::new(fsl_replay::Operation::Check, cause, sources.clone()).outcome_document()
    });
    CheckOutcome { document, sources }
}

struct CheckFiles<'a> {
    source_bytes: Option<&'a [u8]>,
    overlays: &'a std::collections::BTreeMap<PathBuf, Vec<u8>>,
    cancel: &'a filament_exact::Cancel,
}

impl CheckFiles<'_> {
    fn poll(&self) -> Result<()> {
        let _ = self.cancel.poll();
        if let Some(cause) = self.cancel.cause() {
            return Err(RunCause::SpineRun(Box::new(
                fsl_replay::spine::RunRefusal::Cancelled(cause),
            )));
        }
        Ok(())
    }

    fn primary(
        &self,
        intake: &mut Intake<'_>,
        selected: &wire::SourceFile,
        ceiling: usize,
    ) -> Result<FormalSource> {
        self.poll()?;
        let Some(bytes) = self.source_bytes else {
            return intake.source_outside_budget(selected, "source", ceiling);
        };
        let identity = selected.identity.bind("source")?;
        if bytes.len() > ceiling {
            return Err(RunCause::Limit(IntakeLimitKind::FileBytes));
        }
        intake.admit_source(selected, identity, bytes, ceiling)
    }

    fn dependent(
        &self,
        intake: &mut Intake<'_>,
        selected: &wire::SourceFile,
        path: &Path,
        request_member: &str,
    ) -> Result<FormalSource> {
        self.poll()?;
        let Some(bytes) = self.overlays.get(path) else {
            return intake.source(selected, request_member);
        };
        let identity = selected.identity.bind(request_member)?;
        intake.admit_dependent_bytes(bytes.len())?;
        intake.admit_source(selected, identity, bytes, intake.maximum)
    }

    fn extension(&self, intake: &mut Intake<'_>, path: &Path, selected: &str) -> Result<Vec<u8>> {
        self.poll()?;
        let Some(bytes) = self.overlays.get(path) else {
            return intake.file(selected, intake.remaining);
        };
        intake.admit_dependent_bytes(bytes.len())?;
        Ok(bytes.clone())
    }
}

fn check_outcome_inner(
    source_path: &Path,
    inputs: &CheckInputs,
    files: &CheckFiles<'_>,
) -> std::result::Result<
    (fsl_replay::OutcomeDocument, crate::Sources),
    Box<(RunCause, crate::Sources)>,
> {
    let mut intake = check_intake(inputs)
        .map_err(|cause| Box::new((cause, crate::Sources::default())))?
        .with_cancel(files.cancel);
    let run =
        prepare_source_check(source_path, inputs, files, &mut intake).map(|(source, prepared)| {
            match prepared {
                PreparedSourceCheck::DomainUnit => fsl_replay::OutcomeDocument::new(
                    fsl_replay::Operation::Check,
                    Some(fsl_replay::OutcomeStage::I1),
                    filament_semantic_value::catalog::Category::Success,
                ),
                PreparedSourceCheck::Unit {
                    parsed,
                    models,
                    dependencies,
                } => {
                    let mut options = fsl_replay::spine::UnitCheckOptions::new(
                        package_name(source.source().identity()),
                        &models,
                        &dependencies,
                        inputs.limits,
                        intake.bounds(),
                        intake.storage(),
                    );
                    options.integer_division = inputs.integer_division;
                    let checked = fsl_replay::spine::check(&parsed, options);
                    fsl_replay::OutcomeDocument::from_check(&checked)
                }
                PreparedSourceCheck::Refused(failure) => {
                    fsl_replay::OutcomeDocument::from_check(&Err(failure))
                }
            }
        });
    let sources = crate::Sources::from_sources(intake.sources);
    run.map(|document| (document, sources.clone()))
        .map_err(|cause| Box::new((cause, sources)))
}

fn check_intake(inputs: &CheckInputs) -> Result<Intake<'static>> {
    intake_with_bytes(
        Path::new("."),
        FileCounts {
            programs: inputs.libraries.len().saturating_add(1),
            models: inputs.models.len(),
            observations: 0,
            extensions: inputs.extensions.len(),
        },
        inputs.dependent_bytes,
    )
}

enum PreparedSourceCheck {
    DomainUnit,
    Unit {
        parsed: fsl_replay::spine::ParsedUnitSource,
        models: fsl_replay::spine::AdmittedModels,
        dependencies: fsl_replay::spine::DependencyInput,
    },
    Refused(fsl_replay::spine::FrontEndFailure),
}

fn prepare_source_check(
    source_path: &Path,
    inputs: &CheckInputs,
    files: &CheckFiles<'_>,
    intake: &mut Intake<'_>,
) -> Result<(FormalSource, PreparedSourceCheck)> {
    let _ = files.cancel.poll();
    poll_input_cancel(files.cancel, source_path)?;
    validate_check_selections(&inputs.models, "--model")?;
    validate_check_selections(&inputs.libraries, "--library")?;
    let extensions = inputs
        .extensions
        .iter()
        .map(|extension| wire::Extension {
            authority: extension.authority.clone(),
            identity: extension.identity.clone(),
            file: extension.file.to_string_lossy().into_owned(),
            depends_on: extension
                .depends_on
                .iter()
                .map(|(authority, identity)| wire::DefinitionReference {
                    authority: authority.clone(),
                    identity: identity.clone(),
                })
                .collect(),
            capabilities: extension.capabilities.clone(),
        })
        .collect::<Vec<_>>();
    validate_extension_entries(&extensions)?;

    let source_identity = source_path.to_string_lossy();
    let source = files.primary(
        intake,
        &check_source_file(source_path, "filament", &source_identity, "CheckSource"),
        check_source_read_ceiling(inputs.limits.source.source_bytes),
    )?;
    files.poll()?;
    if fsl_model_intake::is_model_unit_source(source.source().text().as_bytes()) {
        compile_formal_model_unit(intake, &source)?;
        return Ok((source, PreparedSourceCheck::DomainUnit));
    }
    let extension_catalog = extension_catalog_using(&extensions, |index, selected| {
        files.extension(intake, &inputs.extensions[index].file, selected)
    })?;
    let cancel = files.cancel;
    let parsed = match fsl_replay::spine::parse_selecting_extensions_context(
        &fsl_replay::spine::ParseRequest {
            source: source.source().identity(),
            path: source.source().path(),
            bytes: source.source().text().as_bytes(),
        },
        fsl_replay::spine::ProfileCatalogInput {
            catalog: &extension_catalog,
            limits: fsl_semantics::library::bundle::ResolvedPackageLimits::default(),
        },
        inputs.limits.source,
        cancel,
        intake.parser_context(),
    ) {
        Ok(parsed) => parsed.into_value(),
        Err(failure) => {
            return Ok((source, PreparedSourceCheck::Refused(failure)));
        }
    };

    let mut declared_models: Vec<&str> = Vec::new();
    for selection in &parsed.unit().selections().models {
        files.poll()?;
        if !declared_models.contains(&selection.identity.as_str()) {
            declared_models.push(selection.identity.as_str());
        }
    }
    let declared_libraries: std::collections::BTreeSet<_> = parsed
        .unit()
        .selections()
        .imports
        .iter()
        .map(|selection| selection.identity.as_str())
        .collect();
    reject_unselected_check_models(&inputs.models, &declared_models)?;
    reject_unselected_check_inputs(&inputs.libraries, "--library", &declared_libraries)?;

    let models = inputs
        .models
        .iter()
        .map(|(identity, path)| {
            Ok(wire::Model {
                format: DOMAIN_PACKAGE_PROFILE.to_owned(),
                source: check_source_file(path, "fsl-command", identity, "CheckModel"),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let model_documents = models
        .iter()
        .zip(&inputs.models)
        .map(|(model, (_, path))| files.dependent(intake, &model.source, path, "models"))
        .collect::<Result<Vec<_>>>()?;
    let packages = package_input_from_formal_sources(intake, &inputs.models, &model_documents)?;
    let admitted_models = match fsl_replay::spine::select(
        &parsed,
        &packages,
        inputs.limits.model,
        intake.bounds(),
        intake.storage(),
    ) {
        Ok(models) => models.into_value(),
        Err(failure) => {
            return Ok((source, PreparedSourceCheck::Refused(failure)));
        }
    };

    let libraries = inputs
        .libraries
        .iter()
        .map(|(identity, path)| {
            let source = files.dependent(
                intake,
                &check_source_file(path, "fsl-command", identity, "CheckLibrary"),
                path,
                "libraries",
            )?;
            Ok(fsl_replay::spine::SuppliedLibrary {
                identity: identity.clone(),
                source: source.source().identity().clone(),
                path: source.source().path().to_owned(),
                bytes: source.source().text().as_bytes().to_vec(),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let dependencies = match fsl_replay::spine::DependencyInput::new(libraries) {
        Ok(dependencies) => dependencies,
        Err(refusal) => {
            let failure = fsl_replay::spine::FrontEndFailure::Refused(Box::new(
                fsl_replay::spine::CompileRefusal::DependencyInput(refusal),
            ));
            return Ok((source, PreparedSourceCheck::Refused(failure)));
        }
    };
    Ok((
        source,
        PreparedSourceCheck::Unit {
            parsed,
            models: admitted_models,
            dependencies,
        },
    ))
}

fn validate_check_selections(selections: &[(String, PathBuf)], option: &str) -> Result<()> {
    let mut identities = std::collections::BTreeSet::new();
    for (identity, path) in selections {
        if identity.is_empty() || path.as_os_str().is_empty() {
            return Err(RunCause::ClauseRequest {
                member: option.to_owned(),
                reason: format!("invalid selection {identity}={}", path.display()),
            });
        }
        if !identities.insert(identity) {
            return Err(RunCause::ClauseRequest {
                member: option.to_owned(),
                reason: format!("identity {identity} was selected more than once"),
            });
        }
    }
    Ok(())
}

/// FR-866: a `--model` identity no `model` declaration selects refuses, naming
/// the identities the source selects in source order.
fn reject_unselected_check_models(
    selections: &[(String, PathBuf)],
    declared: &[&str],
) -> Result<()> {
    if let Some((identity, _)) = selections
        .iter()
        .find(|(identity, _)| !declared.contains(&identity.as_str()))
    {
        let selected = if declared.is_empty() {
            "the source selects no models".to_owned()
        } else {
            format!("the source selects: {}", declared.join(", "))
        };
        return Err(RunCause::ClauseRequest {
            member: "--model".to_owned(),
            reason: format!("--model {identity} is not selected by the source; {selected}"),
        });
    }
    Ok(())
}

fn reject_unselected_check_inputs(
    selections: &[(String, PathBuf)],
    option: &str,
    declared: &std::collections::BTreeSet<&str>,
) -> Result<()> {
    if let Some((identity, _)) = selections
        .iter()
        .find(|(identity, _)| !declared.contains(identity.as_str()))
    {
        return Err(RunCause::ClauseRequest {
            member: option.to_owned(),
            reason: format!("{option} {identity} is not selected by the source"),
        });
    }
    Ok(())
}

fn check_source_file(
    path: &Path,
    authority: &str,
    identity: &str,
    document: &str,
) -> wire::SourceFile {
    wire::SourceFile {
        file: path.to_string_lossy().into_owned(),
        identity: wire::Identity {
            authority: authority.to_owned(),
            identity: identity.to_owned(),
            document: document.to_owned(),
            formal_revision: 1,
        },
    }
}

impl CompileOutcome {
    /// The completed package artifact, with no command wrapper.
    pub fn package_bytes(&self) -> &[u8] {
        self.artifact.bytes()
    }

    /// The outcome projected from the actual staged package result.
    pub fn document(&self) -> &fsl_replay::OutcomeDocument {
        &self.document
    }

    /// Sources admitted while compiling this outcome (FR-865).
    pub fn sources(&self) -> &crate::Sources {
        &self.sources
    }
}

/// Prepared function input retained with its native source correspondence.
pub struct PreparedFunctionRun {
    data: Box<FunctionRunData>,
}

struct FunctionRunData {
    prepare: fsl_eval::execution::PrepareLimits,
    source: FormalSource,
    models: Vec<FormalSource>,
    libraries: Vec<FormalSource>,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    dependencies: fsl_replay::spine::DependencyInput,
    extension_catalog: fsl_semantics::library::bundle::DefinitionCatalog,
    limits: fsl_replay::spine::SpineLimits,
    call: fsl_replay::spine::Call,
    /// The request's resolved E4 output ceiling, shared by emitted result
    /// paths and fields. This is the caller's `emit.output_bytes` bound.
    emit_output_bytes: u64,
    integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    /// FR-960: the call's `requirements`; `None` settles no item.
    requirements: Option<requirements::Requirements>,
    /// FR-1052: which of those items' proofs settle `proved`.
    certification_override: Option<CertificationPolicy>,
    /// The limits its requirement items settle under.
    item_limits: fsl_analyze::analyze::AnalyzeLimits,
}

/// Owned inputs passed to the driver's existing execution pipeline.
pub struct FunctionRunInput {
    /// Admitted source with its authored labels and path.
    pub source: Source,
    /// Package name selected from the authored identity.
    pub package_name: String,
    /// Admitted domain packages.
    pub packages: fsl_semantics::model::intake::ModelPackageInput,
    /// Explicit library dependencies.
    pub dependencies: fsl_replay::spine::DependencyInput,
    /// Caller-supplied `div` and `rem` law for the source program, when one was
    /// present in the request (FR-767).
    pub integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    /// Function, arguments, accounting and supplied-phase limits.
    pub call: fsl_replay::spine::Call,
}

impl PreparedFunctionRun {
    pub(in crate::command) fn requirements(&self) -> Option<&requirements::Requirements> {
        self.data.requirements.as_ref()
    }

    /// Move the request's definition catalog out, leaving the empty one: the
    /// run settles its items over it once, never over a copy.
    pub(in crate::command) fn take_extension_catalog(
        &mut self,
    ) -> fsl_semantics::library::bundle::DefinitionCatalog {
        std::mem::take(&mut self.data.extension_catalog)
    }

    pub(in crate::command) fn certification_override(&self) -> Option<CertificationPolicy> {
        self.data.certification_override
    }

    /// Transfer the prepared typed values without executing a stage.
    pub fn into_input(self) -> FunctionRunInput {
        let data = *self.data;
        FunctionRunInput {
            package_name: package_name(data.source.source().identity()),
            source: data.source.source().clone(),
            packages: data.packages,
            dependencies: data.dependencies,
            integer_division: data.integer_division,
            call: data.call,
        }
    }
}

/// A decoded function or clause request; preparation performs no execution.
pub enum PreparedRun {
    /// A function selection for the existing execution pipeline.
    Function(PreparedFunctionRun),
    /// A clause selection for the existing clause runner.
    Clause(Box<PreparedClauseRun>),
    /// FR-931: a `tl_lowering` request: the clause's valuation run, the
    /// lowering it asks for, and the program text its atoms are named in.
    TlLowering(Box<PreparedLowering>),
    /// FR-100, FR-1039: a call over a selected checked package, run from the
    /// package's own records without compiling source.
    Package(Box<package_run::PreparedPackageRun>),
    /// FSpec FR-190: the result of the direct model-based testing request.
    ModelBasedTest(Box<PreparedModelBasedTestRun>),
    /// FR-1030: a refinement transfer, settled by the native run executor.
    RefinementTransfer(Box<transfer::PreparedTransfer>),
}

/// The direct model-based test record and sources admitted to produce it.
pub struct PreparedModelBasedTestRun {
    value: NativeResult,
    exit_code: u8,
    sources: crate::Sources,
}

/// A typed clause request together with every source admitted to prepare it.
pub struct PreparedClauseRun {
    deadline: Option<analyze::deadline::PreparedDeadline>,
    request: Box<fsl_replay::spine::ClauseRunRequest>,
    sources: crate::Sources,
    emit_output_bytes: u64,
}

impl PreparedClauseRun {
    /// Transfer the typed clause request to the existing runner.
    pub fn into_request(self) -> Box<fsl_replay::spine::ClauseRunRequest> {
        self.request
    }
}

impl std::ops::Deref for PreparedClauseRun {
    type Target = fsl_replay::spine::ClauseRunRequest;

    fn deref(&self) -> &Self::Target {
        &self.request
    }
}

impl std::ops::DerefMut for PreparedClauseRun {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.request
    }
}

impl PreparedRun {
    #[implements("FR-287-AC-15")]
    fn operation(&self) -> fsl_replay::Operation {
        match self {
            Self::Clause(_) => fsl_replay::Operation::Monitor,
            Self::Package(package) => package.operation(),
            Self::Function(_)
            | Self::TlLowering(_)
            | Self::ModelBasedTest(_)
            | Self::RefinementTransfer(_) => fsl_replay::Operation::Execute,
        }
    }

    fn admitted_sources(&self) -> crate::Sources {
        match self {
            Self::Function(prepared) => crate::Sources::from_sources(
                std::iter::once(prepared.data.source.source().clone())
                    .chain(
                        prepared
                            .data
                            .models
                            .iter()
                            .map(|source| source.source().clone()),
                    )
                    .chain(
                        prepared
                            .data
                            .libraries
                            .iter()
                            .map(|source| source.source().clone()),
                    ),
            ),
            Self::Clause(request) => request.sources.clone(),
            Self::TlLowering(prepared) => prepared.sources.clone(),
            Self::Package(prepared) => prepared.sources(),
            Self::ModelBasedTest(prepared) => prepared.sources.clone(),
            Self::RefinementTransfer(prepared) => {
                crate::Sources::from_sources([prepared.source.source().clone()])
            }
        }
    }
}

/// The reason an analyze outcome could not be read. A read that stopped at the
/// byte ceiling names the `replay.input_bytes` setting and the value that
/// would have admitted it.
fn outcome_read_reason(error: &AnalyzeReadError) -> String {
    if let AnalyzeReadError::Outcome(fsl_replay::OutcomeReadError::Canonical(
        filament_canonical::ReadError::Limit(limit),
    )) = error
    {
        if limit.kind == filament_canonical::LimitKind::InputBytes {
            return format!(
                "the outcome needs {} bytes but replay.input_bytes is {}; \
                 raise it with --limit replay.input_bytes={}",
                limit.required, limit.bound, limit.required
            );
        }
    }
    error.to_string()
}

/// Original intake failure, without recovering typed data from display messages.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum RunCause {
    /// The kernel stopped a bounded command operation; retain the original stop.
    #[error(
        "bounded command operation stopped: {}",
        fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(.0).1
    )]
    NativeStop(filament_exact::Stop),
    /// The independent strict package-read storage owner stopped admission.
    #[error(
        "the strict package read reached its storage bound: {}",
        fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).1
    )]
    PackageReadStopped {
        /// The original bounded reader stop.
        stop: filament_exact::Stop,
        /// The common stop record produced by the reader's owner.
        record: Box<fsl_foundation::stop_record::StopRecord>,
        /// The package pointer, if the reader supplied one.
        pointer: Option<String>,
    },
    /// A typed model-based plan failure, retaining its nested stop or refusal.
    #[error("model-based plan failed: {0:?}")]
    ModelBasedPlan(Box<fsl_eval::simulation::model::ModelBasedTestError>),
    /// Cancellation observed while admitting a named input.
    #[error("the operation was cancelled at input {operand}")]
    InputCancelled {
        /// The first cancellation cause reported by the original handle.
        cause: filament_exact::CancelCause,
        /// The caller's input operand.
        operand: String,
    },
    /// The original runtime constructor stopped with its actual native cause.
    #[error("resource_exhausted/allocation-failed: {requested} bytes")]
    NativeConstruction {
        /// The original physically refused allocator request.
        requested: usize,
        /// The original checked expression point, when retained by evaluation.
        location: Option<filament_semantic_value::location::ExpressionLocation>,
    },
    /// The original native outcome retained by an existing shared finding.
    #[error("native construction failed: {0:?}")]
    NativeConstructionShared(std::sync::Arc<fsl_eval::simulation::model::ClauseOutcome>),
    /// The original conjunction owner of a native plan allocation failure.
    #[error("native plan construction failed")]
    NativeConstructionRetained(fsl_eval::simulation::model::SharedClauseOutcome),
    /// The original state or policy identity encoder stopped during planning.
    #[error(transparent)]
    PlanEncoding(fsl_foundation::diagnostic::EncodingRefusal),
    /// The original plan transition constructor and its exact input site.
    #[error(transparent)]
    PlanTransition(filament_semantic_value::model_transition::InvalidModelTransition),
    /// The original operation identity refusal after transition construction.
    #[error(transparent)]
    PlanTransitionIdentity(filament_semantic_value::semantic_node::IdentityRefusal),
    /// An original native plan predicate stopped without a Boolean reading.
    #[error("native plan predicate reading failed: {code}", code = cause::plan_predicate_catalog(.0))]
    PlanTimedPredicate(fsl_eval::simulation::model::SharedClauseOutcome),
    /// A native plan buffer's requested layout is not representable.
    #[error("resource_exhausted/reservation-size-overflow: {requested} bytes")]
    PlanStorageCapacity {
        /// The native requested size, or the saturated size on overflow.
        requested: usize,
    },
    /// Local file could not be opened, read or written.
    #[error("cannot access {path}: {error}")]
    Io {
        /// Actual selected filesystem path.
        path: PathBuf,
        /// Original operating-system error.
        #[source]
        error: io::Error,
    },
    /// Closed request decoding failed.
    #[error("invalid request: {0}")]
    Json(#[from] serde_json::Error),
    /// FR-640: the request carries `clocks` and the caller also supplied a
    /// clocks override (the driver's `--clocks`).
    #[error(
        "invalid request: clocks is given both in the request and as a clocks override (--clocks); give it once"
    )]
    ClocksGivenTwice,
    /// FR-810: the request carries `output` and the caller also supplied an
    /// output override (the driver's `--output`).
    #[error(
        "invalid request: output is given both in the request and as an output override (--output); give it once"
    )]
    OutputGivenTwice,
    /// FR-255 Behavior 15: the run route cannot apply a caller override.
    #[error(
        "invalid request: the {member} override cannot be applied to a {route} run; remove it"
    )]
    OverrideUnapplied {
        /// The run route.
        route: overrides::RunRoute,
        /// The override member or setting name.
        member: &'static str,
    },
    /// FR-810: a file or directory already exists at the output path.
    #[error("invalid request: output {path} already exists; FSL never overwrites an existing path", path = path.display())]
    OutputExists {
        /// The existing output path.
        path: PathBuf,
    },
    /// FSpec FR-817 / FR-286: the export was made but its file could not be
    /// written: an output failure after S4.
    #[error("cannot write the export to {path}: {error}")]
    ExportOutput {
        /// The file the export was to create.
        path: PathBuf,
        /// Original operating-system error.
        #[source]
        error: io::Error,
    },
    /// FSpec FR-817: the export mapper failed on a construct it does not lower.
    #[error("the export mapper does not lower {construct}: {reason}")]
    ExportMapper {
        /// The construct the mapper stopped at.
        construct: String,
        /// Why it stopped.
        reason: String,
    },
    /// FR-1015: an `export` member the request reader refuses, with its
    /// FR-805 cause (`missing-member`, `invalid-value`, `wrong-value-kind`,
    /// `unknown-member`) apart from the message.
    #[error("invalid export request member {path}: {cause}: {reason}")]
    ExportRequest {
        /// The JSON pointer of the member at fault.
        path: String,
        /// The FR-805 cause.
        cause: &'static str,
        /// Why the member is refused.
        reason: String,
    },
    /// FR-1015-AC-17: a protocol binding has the same invalid-request
    /// classification as the analyze reader, while retaining its export
    /// request pointer for the caller.
    #[error("invalid analyze request member {path}: {reason}")]
    ExportProtocolRequest {
        /// The export protocol binding at fault.
        path: String,
        /// Why the binding is refused.
        reason: String,
    },
    /// FR-1038: a `verification_plan` member the request reader refuses, with
    /// its FR-805 cause apart from the message.
    #[error("invalid verification plan request member {path}: {cause}: {reason}")]
    PlanRequest {
        /// The JSON pointer of the member at fault.
        path: String,
        /// The FR-805 code: `invalid_runtime_input` for a member defect, the
        /// selection's `missing_declaration` or `ambiguous_declaration`.
        code: Code,
        /// The FR-805 cause.
        cause: &'static str,
        /// Why the member is refused.
        reason: String,
    },
    /// FR-1037: a `synthesis` member the request reader refuses, with the
    /// FSpec FR-823 catalog code and FR-805 cause apart from the message.
    #[error("invalid synthesis request member {path}: {cause}: {reason}")]
    SynthesisRequest {
        /// The JSON pointer of the member at fault.
        path: String,
        /// The catalog code of the refusal.
        code: Code,
        /// The FR-805 cause.
        cause: &'static str,
        /// Why the member is refused.
        reason: String,
        /// The greatest stage reached before this declaration-selection refusal.
        last_stage: Option<fsl_replay::OutcomeStage>,
    },
    /// A well-typed plan source form whose supported evaluator cannot
    /// completely construct its candidate set.
    #[error("{}", .diagnostic.message)]
    SynthesisUnsupported {
        /// The refusal at the authored objective expression.
        diagnostic: Box<Diagnostic>,
        /// The unbuilt feature, when FR-272 requires it in the typed cause.
        feature: Option<String>,
        /// The owning declaration, when FR-272 requires it in the typed cause.
        declaration: Option<String>,
        /// The exact selected profile, when FR-272 requires it in the typed cause.
        profile: Option<String>,
    },
    /// The original typed admission defect of the authored initial snapshot.
    #[error("initial snapshot {file} refused: {}/{}", .record.catalog.code(), .record.catalog.cause())]
    SynthesisSnapshot {
        /// The supplied file.
        file: String,
        /// Unchanged catalog, named fields, kernel cause and typed path.
        record: Box<fsl_semantics::model::observation::AdmissionRecord>,
    },
    /// FR-752: a typed model-based-test request refusal with its catalog code
    /// and cause.
    #[error("invalid model_based_test request member {path}: {cause}")]
    ModelBasedTestRequest {
        /// The catalog code of the refusal.
        code: Code,
        /// The JSON pointer of the member at fault.
        path: String,
        /// The FR-805 cause retained by the evaluator.
        cause: &'static str,
        /// The checked generation root, when the evaluator names one.
        root: Option<Box<wire::model_based_test_result::Root>>,
    },
    /// FR-312: a clause request member cannot form a typed selection.
    #[error("invalid clause request member {member}: {reason}")]
    ClauseRequest {
        /// The wire member or observation key at fault.
        member: String,
        /// Why this member is invalid.
        reason: String,
    },
    /// FR-644: an invalid monitor target has one stable request diagnostic.
    #[error("invalid request member /request/target: {reason}")]
    MonitorTargetRequest {
        /// Why the target is invalid.
        reason: String,
    },
    /// FR-1039: a member whose run builds states over the package's model
    /// world, selected over a `{file}` package that carries no handoff rows.
    #[error("invalid clause request member {member}: it needs a package selected as a directory")]
    RequiresDirectory {
        /// The wire member that needs the handoff rows.
        member: String,
    },
    /// FR-1031: a native-run transfer declaration failed after compilation
    /// while names, relationships, and clause families were being selected.
    #[error("refinement transfer {stage} refused at {member}: {message}")]
    TransferSelection {
        /// The spine stage the refusal belongs to: `select` or `admit`.
        stage: &'static str,
        /// The selected request member.
        member: String,
        /// The stable selection cause.
        cause: &'static str,
        /// The catalogued diagnostic code.
        code: Code,
        /// Why this member was refused.
        message: String,
        /// The refusal's `details` members.
        details: serde_json::Map<String, serde_json::Value>,
    },
    /// Typed output serialization failed.
    #[error("cannot serialize native result: {0}")]
    Output(#[source] serde_json::Error),
    /// A typed clause report failed canonical wire production.
    #[error("cannot serialize clause-run result: {0}")]
    ClauseOutput(#[source] std::pin::Pin<Box<fsl_replay::spine::NativeRunResultError>>),
    /// FR-1047: required request members the document lacks, all at once.
    #[error("{message}")]
    MissingMembers {
        /// The refusal's message.
        message: String,
        /// `details.missing`: a pointer, or the pointers of a one-of group.
        missing: Vec<serde_json::Value>,
    },
    /// FR-1047: a request format the entry does not read.
    #[error("{message}")]
    FormatNotRead {
        /// The refusal's message.
        message: String,
        /// The formats the entry reads, in FR-1047's order.
        accepted: Vec<&'static str>,
    },
    /// A command intake ceiling stopped the request.
    #[error("{0} limit exceeded")]
    Limit(IntakeLimitKind),
    /// Existing IR identifier validation failed.
    #[error("{message}")]
    Identifier {
        /// The shared diagnostic retained in the structured JSON details.
        diagnostic: Box<ir::Diagnostic>,
        /// Plain request-facing sentence, without Rust's `Debug` rendering.
        message: String,
    },
    /// Existing source/parser/profile failure with no linking or checking context.
    #[error("{0}")]
    Native(#[from] Box<Diagnostic>),
    /// One source refusal retained in native and canonical typed projections.
    #[error("{0}")]
    Source(#[source] Box<SourceFailure>),
    /// A model-unit compiler refusal at I1, retaining its exact source cause.
    #[error("{0}")]
    ModelUnit(#[source] Box<ModelUnitFailure>),
    /// A package-input refusal while parsing selected Semantic IR documents.
    #[error("model package input refusal: {}", .0.detail)]
    ModelPackageInput(Box<fsl_semantics::model::normalize::ModelRefusal>),
    /// I1 refused one of the checked package's declared model selections.
    #[error(
        "model selection {alias:?} ({identity:?}) refused: {cause:?}",
        alias = .0.alias,
        identity = .0.identity,
        cause = .0.cause
    )]
    UnitIntake(Box<fsl_semantics::model::intake::UnitIntakeRefusal>),
    /// A `1-draft` program's request selects what spine compile does not
    /// take.
    #[error("a complete-V1 program compiles alone; the request selects {0}")]
    CompleteSelection(CompleteSelection),
    /// FR-031: an extracted program is a run input, not a source-only compile.
    #[error("an extracted program requires run")]
    ExtractionRequiresRun,
    /// FR-031-AC-6: the request cannot select a package artifact and extracted source.
    #[error("an extracted program cannot select a package artifact")]
    ExtractionPackageConflict,
    /// FR-031-AC-6: exactly one authored clause binding is required.
    #[error("extracted program has {actual} clause bindings; expected exactly one")]
    ExtractionClauseCount {
        /// Number of bindings supplied in the request.
        actual: usize,
    },
    /// FR-031-AC-7: Quire rejected the clause-only semantic context.
    #[cfg(feature = "filament-extraction")]
    #[error("Quire rejected the clause-only context")]
    InvalidQuireContext {
        /// Unchanged diagnostics returned by Quire's semantic-block validator.
        diagnostics: Vec<fsl_source::SemanticFailure>,
    },
    /// FR-031: extraction failed after the request's Quire context validated.
    #[cfg(feature = "filament-extraction")]
    #[error("{message}")]
    ExtractionFailure {
        /// FR-030's catalog code.
        code: Code,
        /// The command-error stage for this extraction failure.
        stage: ExtractionFailureStage,
        /// Original identity, selected binding and any completed Quire outcome.
        details: serde_json::Map<String, serde_json::Value>,
        /// The upstream extraction diagnostic.
        message: String,
    },
    /// FR-027/FR-480: a source-unit list must not be empty.
    #[error("the compile program has no source units")]
    EmptyCompileProgram,
    /// FR-931: `tl_lowering.correspondence` names no TL correspondence.
    #[error(
        "unknown_profile/unsupported-selection: tl_lowering.correspondence {value:?} is none of mltl.closed-trace/v1, mltl.online-prefix/v1, mltl.origin-complete-history/v1 and mltl.infinite-trace/v1"
    )]
    TlCorrespondence {
        /// The value given.
        value: String,
    },
    /// FR-767: `integer_division` names no supported division law.
    #[error(
        "unknown_profile/unsupported-selection: integer-division law `{value}` supplied by `{member}` is not one of euclidean, floor and truncating"
    )]
    IntegerDivisionLaw {
        /// The member that supplied the value.
        member: String,
        /// The value given.
        value: String,
    },
    /// FR-931: `tl_lowering.clause` names no temporal clause of the program.
    #[error(
        "missing_declaration/missing-name: tl_lowering.clause {name:?} names no temporal clause"
    )]
    TlClause {
        /// The name given.
        name: String,
    },
    /// FR-931: the model subject builder refused the
    /// `cross_evaluate.initial` snapshot (FR-120's admission refusals).
    #[error("tl_lowering.cross_evaluate.initial is refused: {}/{}", .0.catalog.code(), .0.catalog.cause())]
    TlSubject(Box<fsl_semantics::model::observation::AdmissionRecord>),
    /// FR-931: the lowering of a supported clause broke an invariant.
    #[error("the TL lowering faulted: {0}")]
    TlFault(String),
    /// The request's `libraries` are refused before any library is read.
    #[error("the request's libraries are refused: {0}")]
    Libraries(LibrarySelection),
    /// The request's extension definition catalog is invalid.
    #[error("the request's extension definitions are refused: {0}")]
    ExtensionCatalog(String),
    /// An extension names a capability outside the closed complete-V1
    /// inventory; it cannot be dropped, so the request is unsupported rather
    /// than malformed.
    #[error("the request's extension names an unknown required capability: {0}")]
    UnknownExtensionCapability(String),
    /// FR-027: the request's `call_site` selection is refused over the checked
    /// package, or locating it broke an invariant.
    #[error("{0}")]
    CallSite(Box<fsl_replay::CallSiteRefusal>),
    /// Spine compile of a `1-draft` program refused at one stage.
    #[error("{}", .0.refusal)]
    Spine(Box<SpineFailure>),
    /// A spine refusal with a position in an extension-definition input.
    #[error("{}", .failure.refusal)]
    SpineInputLocus {
        /// The stage's typed refusal and program it concerns.
        failure: Box<SpineFailure>,
        /// The caller-input location of the malformed extension member.
        locus: Box<fsl_replay::OutcomeLocus>,
    },
    /// FR-100: a `1-draft` native-run/1 request carries a member the run
    /// command does not admit for it, or carries no `call`.
    #[error("a 1-draft program runs through the spine; the request selects {0}")]
    CompleteRunSelection(CompleteRunSelection),
    /// FR-960: a `call.requirements.items` entry names a claim that is no
    /// item of the call; refused at stage `call` before any item is
    /// negotiated.
    #[error(
        "missing_declaration: call.requirements names the claim {claim}, which is no item of the call"
    )]
    UnknownRequirementClaim {
        /// The claim as the request spells it.
        claim: serde_json::Value,
    },
    /// FR-526, FR-966: a timestamped run's correction relation or
    /// admitted late observations are refused at stage `evaluate`, and no
    /// result document or ledger is written.
    #[error("invalid_runtime_input: the run's correction is refused: {0}")]
    TemporalCorrection(fsl_replay::spine::CorrectionRefusal),
    /// FR-100: the spine run entry refused, at its own stage and cause code.
    #[error("{0}")]
    SpineRun(Box<fsl_replay::spine::RunRefusal>),
    /// FR-276 and FR-963: a call stopped at publication, with the already
    /// settled requirement items retained beside its typed cancellation.
    #[error("{}", .0.refusal)]
    CancelledCallRequirements(Box<CancelledCallRequirements>),
    /// FR-620: a `native-analyze/1` request member is unknown, forbidden,
    /// mistyped or inconsistent, or a document of another format was
    /// handed to the analyze reader or an analyze document to another
    /// reader.
    #[error("invalid analyze request member {member}: {reason}")]
    AnalyzeRequest {
        /// The member at fault.
        member: String,
        /// Why it is refused.
        reason: String,
    },
    /// FSpec FR-833: a `native-prove/1` request member is unknown,
    /// forbidden, mistyped or inconsistent. Prove shares the analyze
    /// reader; this is its refusal under the prove request's own name.
    #[error("invalid prove request member {member}: {reason}")]
    ProveRequest {
        /// The member at fault.
        member: String,
        /// Why it is refused.
        reason: String,
    },
    /// FSL FR-1033: a `memory` entry names no outermost `parallel` of a
    /// protocol of the package, or two entries name one
    /// (`invalid_runtime_input`/`invalid-value`).
    #[error("invalid analyze request member {member}: {reason}")]
    AnalyzeMemory {
        /// The entry at fault, by its pointer.
        member: String,
        /// Why it is refused.
        reason: String,
    },
    /// FR-620: a `subject.universes` entry names no provisioned snapshot
    /// (`invalid-request`), or a population of a referenced snapshot is
    /// incomplete (`incomplete_population`).
    #[error("{0}")]
    AnalyzeUniverse(fsl_analyze::analyze::document::UniverseRefusal),
    /// FR-850: the strict checked-package reader or the request's model
    /// supply refused the selected package before any item resolved.
    #[error("{message}")]
    AnalyzePackage {
        /// The catalogued code of the refusal.
        code: Code,
        /// The reader's typed cause tag.
        cause: Option<String>,
        /// The RFC 6901 pointer the reader names.
        pointer: Option<String>,
        /// The refusal, naming the identity or pointer at fault.
        message: String,
    },
    /// A strict checked-package read reached one of its named resource limits.
    #[error("{message}")]
    PackageReadLimit {
        /// The reader's catalog fields for the refused charge.
        limit: Box<fsl_foundation::diagnostic::LimitExceeded>,
        /// The package pointer, when the reader supplied one.
        pointer: Option<String>,
        /// The refusal, including the package selection path.
        message: String,
    },
    /// A funded native table read reached one of its named resource limits.
    #[error("{message}")]
    NativeJoinLimit {
        /// The original native charge's catalog fields.
        limit: Box<fsl_foundation::diagnostic::LimitExceeded>,
        /// The table-read context of the refusal.
        message: String,
    },
    /// The package emission required by a routed monitor item reached its
    /// caller's emission ceiling before the monitor stream opened.
    #[error("stage_limit_exceeded: {limit}")]
    MonitorEmissionLimit {
        /// The emitter's original setting, bound and attempted count.
        limit: Box<fsl_foundation::diagnostic::LimitExceeded>,
        /// The first unpaid source-use producer position, when charged.
        locus: Option<fsl_semantics::check::SourceUseLocus>,
    },
    /// A kernel stop while emitting a provider-routed monitor package.
    #[error(
        "monitor package emission {}",
        if matches!(.stop, filament_exact::Stop::Cancelled { .. }) {
            "cancelled"
        } else {
            "stopped"
        }
    )]
    MonitorEmissionStop {
        /// The emitter's stop, including requested cancellation.
        stop: filament_exact::Stop,
    },
    /// FR-620: a request member FSL admits but does not implement yet
    /// (`unsupported_construct`/`not-yet-implemented`, FR-763), such as a
    /// checked-package selection (QSL-2271).
    #[error(
        "unsupported_construct/not-yet-implemented: analyzing a {member} selection is not implemented yet{detail}"
    )]
    AnalyzeNotYetImplemented {
        /// The request member the gap is in.
        member: &'static str,
        /// What of the request is pending: empty, or the item family and
        /// request index the gap is at.
        detail: String,
        /// The package node the gap is at, in words, when the gap has one.
        locus: Option<String>,
        /// The selected item when one declaration stopped package admission.
        item: Option<Box<fsl_analyze::analyze::document::PendingPackageItem>>,
    },
    /// A timed package operation joins one clock clause to more than one
    /// matching state precondition. This is an explicit unsupported shape,
    /// not a missing implementation cause.
    #[error(
        "unsupported_construct/ambiguous-timed-precondition: timed operation at a checked node has {count} matching preconditions"
    )]
    AnalyzeAmbiguousTimedPrecondition {
        /// The operation anchor whose precondition join was ambiguous.
        node: fsl_package::CheckedNodeId,
        /// Number of matching preconditions.
        count: usize,
    },
    /// A timed package operation joins one reset to more than one matching
    /// state postcondition. This is an explicit unsupported shape.
    #[error(
        "unsupported_construct/ambiguous-timed-postcondition: timed operation at a checked node has {count} matching postconditions"
    )]
    AnalyzeAmbiguousTimedPostcondition {
        /// The operation anchor whose postcondition join was ambiguous.
        node: fsl_package::CheckedNodeId,
        /// Number of matching postconditions.
        count: usize,
    },
    /// FR-624: the shared subject binding or source provision of an
    /// analyze request was refused before any item ran.
    #[error("{0}")]
    AnalyzeRefused(Box<fsl_analyze::analyze::AnalyzeRefusal>),
    /// Original recording-result admission failure under its retained analyze owner.
    #[error("{0}")]
    RecordingResultRead(#[source] AnalyzeReadError),
    /// The current analyze operation's outcome reader refused its own record.
    #[error("analyze outcome could not be read: {}", outcome_read_reason(.0))]
    AnalyzeOutcomeRead(#[source] AnalyzeReadError),
    /// FR-644: the monitor session refused the request, with FR-643's record.
    #[error("{0}")]
    MonitorRefused(Box<fsl_analyze::monitor::MonitorRefusal>),
    /// The driver's monitor preparation exceeded its bound before the stream opened.
    #[error(transparent)]
    MonitorPreparation(#[from] PreparationRefusal),
    /// An analyze run faulted while writing its document.
    #[error("the analyze run faulted")]
    AnalyzeFault,
    /// Original native warning accounting refusal.
    #[error(transparent)]
    AnalyzeAccounting(fsl_replay::outcome::accounting::AccountingError),
    /// The plan's real output owner refused a projected field, value path or
    /// trace materialization charge.
    #[error("plan output admission failed: {0}")]
    PlanOutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// The operation-owned contextual composition preserved its typed refusal.
    #[error(transparent)]
    AnalyzeComposition(Box<fsl_analyze::analyze::document::CompositionSettlementRefusal>),
    /// FSL FR-621 "Node ids in an item": the request's package, or a dependency
    /// an item is analyzed over, has no admitted emission, so the document's
    /// node ids cannot be held. The run stops with the limit or the reader's
    /// own category and writes no document, never an internal failure.
    #[error("{}", analyze::emission_message(.0))]
    AnalyzeEmission(fsl_analyze::analyze::GraphUnavailable),
    /// FR-644: a monitor run faulted.
    #[error("the monitor run faulted")]
    MonitorFault,
    /// FR-862: a `native-replay/1` request member is outside FSpec
    /// FR-336's replay request mapping, missing, or does not decode.
    #[error("invalid replay request: {0}")]
    ReplayRequest(crate::replay_request::RequestDefect),
    /// FR-862: a `byte_provision` file could not be read, or exceeds the
    /// request's file-count or byte ceilings.
    #[error("replay byte_provision file {bytes_path}: {cause}")]
    ReplayBytes {
        /// The row's `bytes_path`, as the request spells it.
        bytes_path: String,
        /// Why the file was not read.
        cause: Box<RunCause>,
    },
    /// FR-862: FR-071 or FR-098 refused the decoded replay request.
    #[error("{}", .0.refusal)]
    Replay(Box<replay::ReplayFailure>),
    /// FR-862: the settled replay has no FR-323 per-item result encoding.
    #[error("cannot serialize replay result: {error}")]
    ReplayOutput {
        /// The codec failure.
        #[source]
        error: std::pin::Pin<Box<fsl_replay::CauseCodecError>>,
        /// The zero-based position of the row that failed to encode.
        row_position: usize,
    },
    /// An item run violated an internal runtime invariant.
    #[error("an items run faulted")]
    ItemsFault,
}

pub(super) fn package_read_limit_details(
    limit: &fsl_foundation::diagnostic::LimitExceeded,
    pointer: Option<&str>,
) -> serde_json::Map<String, serde_json::Value> {
    let mut details = serde_json::Map::from_iter([
        (
            "kind".to_owned(),
            serde_json::Value::String(limit.kind().catalog_cause().to_owned()),
        ),
        (
            "bound".to_owned(),
            serde_json::Value::String(limit.configured_bound().to_string()),
        ),
        (
            "actual".to_owned(),
            serde_json::Value::String(limit.actual().to_string()),
        ),
        (
            "setting".to_owned(),
            serde_json::Value::String(limit.setting().name().to_owned()),
        ),
    ]);
    if let Some(pointer) = pointer {
        details.insert(
            "path".to_owned(),
            serde_json::Value::String(pointer.to_owned()),
        );
    }
    details
}

#[implements("FR-286-AC-20")]
pub(super) fn monitor_emission_limit_details(
    limit: &fsl_foundation::diagnostic::LimitExceeded,
    locus: Option<fsl_semantics::check::SourceUseLocus>,
) -> serde_json::Map<String, serde_json::Value> {
    use fsl_semantics::check::SourceUseLocus;

    let mut details = package_read_limit_details(limit, None);
    if let Some(locus) = locus {
        let (kind, index) = match locus {
            SourceUseLocus::Root(index) => ("root", index),
            SourceUseLocus::Edge(index) => ("edge", index),
            SourceUseLocus::Record(index) => ("record", index),
            SourceUseLocus::SourceMap(index) => ("source-map", index),
            SourceUseLocus::OutputRow(index) => ("output-row", index),
            SourceUseLocus::ModelAlias(index) => ("model-alias", index),
            SourceUseLocus::CompositeAlias(index) => ("composite-alias", index),
            SourceUseLocus::SourceDeclaration(index) => ("source-declaration", index),
            SourceUseLocus::CanonicalNode(index) => ("canonical-node", index),
        };
        details.insert(
            "locus".to_owned(),
            serde_json::json!({"kind": kind, "index": index}),
        );
    }
    details
}

/// The strict reader owns its byte ceiling independently of the route's
/// builder and native join owners.
#[implements("FR-255-AC-51")]
fn package_read_exec(
    bounds: &filament_exact::Bounds,
    limits: fsl_package_base::V2ReadLimits,
) -> fsl_foundation::exec::Exec<'_> {
    fsl_foundation::exec::Exec::route_root(
        bounds,
        fsl_foundation::exec::StorageOwner::new(
            filament_exact::StorageBudget::new(
                filament_exact::StorageClass::Workspace,
                limits.read_storage_bytes,
            ),
            fsl_foundation::Setting::I2ReadStorageBytes.name(),
        ),
    )
}

/// Preserve the original reader denial and project it using the actual
/// read owner's setting, including its exact or lower-bound needed amount.
#[implements("FR-255-AC-51", "FR-286-AC-42")]
fn package_read_stopped(
    refusal: &fsl_package::PackageAdmissionRefusal,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Option<RunCause> {
    use filament_exact::{PhysicalStop, Stop};
    let fsl_package::PackageAdmissionReaderFailure::Stopped(
        stop @ Stop::Physical(PhysicalStop::WorkspaceLimit { .. }),
    ) = refusal.reader_failure.as_deref()?
    else {
        return None;
    };
    Some(match exec.stop_record(stop.clone()) {
        Ok(record) => RunCause::PackageReadStopped {
            stop: stop.clone(),
            record,
            pointer: refusal.pointer.clone(),
        },
        Err(fsl_foundation::stop_record::NotAStop(stop)) => RunCause::NativeStop(stop),
    })
}

/// FR-286's common stop, with the package reader's owned pointer when present.
#[implements("FR-286-AC-42")]
fn package_read_stop_details(
    record: &fsl_foundation::stop_record::StopRecord,
    pointer: Option<&str>,
) -> serde_json::Map<String, serde_json::Value> {
    let stop = fsl_foundation::stop_record::wire_at(record, pointer)
        .expect("a portable stop and package pointer serialize as JSON");
    serde_json::Map::from_iter([(
        "stop".to_owned(),
        serde_json::Value::Object(stop),
    )])
}

#[cfg(feature = "filament-extraction")]
/// Stage that refused a Markdown extraction request.
#[derive(Clone, Copy, Debug)]
pub enum ExtractionFailureStage {
    /// The authored binding did not identify an extracted clause.
    Selection,
    /// Quire rejected or could not provide the clause context.
    Quire,
}

/// The two owner projections of the same source-intake refusal.
#[derive(Debug, thiserror::Error)]
#[error("{native}")]
pub struct SourceFailure {
    #[source]
    native: Box<Diagnostic>,
    diagnostic: Box<fsl_cst::diagnostic::CompleteDiagnostic>,
}

/// A model-unit refusal projected from the forms-owned S1 wrapper.
#[derive(Debug, thiserror::Error)]
#[error("{native}")]
pub struct ModelUnitFailure {
    #[source]
    native: Box<Diagnostic>,
    diagnostic: Box<fsl_forms::cst::CompleteDiagnostic>,
}

/// A request selection FR-100 does not admit for a `1-draft` program's
/// native-run/1 request.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum CompleteRunSelection {
    /// The request selects a model source in a native rule-model format.
    NativeModel,
    /// The request carries no `call`.
    NoCall,
}

impl std::fmt::Display for CompleteRunSelection {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::NativeModel => "a native rule-model source",
            Self::NoCall => "no call",
        })
    }
}

/// A spine refusal of a `1-draft` program, with the program it concerns.
#[derive(Debug)]
pub struct SpineFailure {
    /// The program's four source labels.
    pub source: fsl_foundation::SourceIdentity,
    /// The program's request-selected path.
    pub path: String,
    /// The refused region rendered over the program, when the stage records
    /// one.
    pub span: Option<fsl_foundation::LocatedSpan>,
    /// The stage's typed refusal.
    pub refusal: fsl_replay::spine::CompileRefusal,
}

impl From<ir::Diagnostic> for RunCause {
    #[ix_trace_rs::string_edge]
    fn from(value: ir::Diagnostic) -> Self {
        let message = if value.path.ends_with(".formal_revision") {
            value.message.clone()
        } else {
            format!("invalid request identifier: {}", value.message)
        };
        Self::Identifier {
            message,
            diagnostic: Box::new(value),
        }
    }
}

/// The run cause of a result whose node ids could not be held: the typed
/// emission cause when its package has no graph, an internal failure when an
/// id has no held form.
pub(crate) fn identity_cause(
    error: fsl_analyze::analyze::document::HeldIdentityError,
) -> std::result::Result<RunCause, filament_exact::Stop> {
    Ok(match error {
        fsl_analyze::analyze::document::HeldIdentityError::NoGraph(cause) => {
            RunCause::AnalyzeEmission(cause)
        }
        fsl_analyze::analyze::document::HeldIdentityError::Stopped(stop) => return Err(stop),
        fsl_analyze::analyze::document::HeldIdentityError::NotInGraph(_) => RunCause::AnalyzeFault,
    })
}

#[implements("FR-621-AC-36")]
fn recording_read_code(error: &AnalyzeReadError) -> Code {
    use analyze::AnalyzeMeaningError;
    use AnalyzeReadError as Read;
    match error {
        Read::RecordingPreparation(failure) => failure.native_prefix().map(|native| {
            Code::from_code(fsl_analyze::protocol_analysis::recording::RecordingRefusal::native_prefix_code(native).code())
                .unwrap_or(Code::RuntimeInvariant)
        }).unwrap_or(Code::RuntimeInvariant),
        Read::NativePrefix(native) => Code::from_code(
            fsl_analyze::protocol_analysis::recording::RecordingRefusal::native_prefix_code(native).code(),
        ).unwrap_or(Code::RuntimeInvariant),
        Read::NativeJoin(native) => native
            .limit()
            .and_then(|limit| {
                use filament_semantic_value::catalog::CatalogCoded;
                Code::from_code(limit.catalog_code().code())
            })
            .unwrap_or(Code::RuntimeInvariant),
        Read::Cancelled(_) => Code::Cancelled,
        Read::Stopped(stop) => {
            fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).0
        }
        Read::ReplayStopped(stop) => replay_read_stop_catalog(stop).0,
        Read::Limit { .. } | Read::ReplayLimit => Code::StageLimitExceeded,
        Read::Unsupported(_) | Read::Meaning(AnalyzeMeaningError::Unavailable) => {
            Code::UnsupportedConstruct
        }
        Read::Outcome(error) => match error {
            fsl_replay::OutcomeReadError::Canonical(error) => recording_canonical_read_code(error),
            fsl_replay::OutcomeReadError::Encoding(_)
            | fsl_replay::OutcomeReadError::SchemaDefinition(_) => Code::RuntimeInvariant,
            fsl_replay::OutcomeReadError::Recording { .. }
            | fsl_replay::OutcomeReadError::Schema(_)
            | fsl_replay::OutcomeReadError::Member { .. }
            | fsl_replay::OutcomeReadError::Diagnostics(_) => Code::InvalidResult,
        },
        Read::Record(error) => Code::from_code(error.cause.code()).unwrap_or(Code::InvalidResult),
        Read::Assignments(error) => {
            Code::from_code(error.catalog().0).unwrap_or(Code::InvalidResult)
        }
        Read::Request(error) => {
            Code::from_code(error.cause.code()).unwrap_or(Code::RuntimeInvariant)
        }
        Read::CanonicalRead(error) => recording_canonical_read_code(error),
        Read::Canonical(error) | Read::Meaning(AnalyzeMeaningError::Canonical(error)) => {
            recording_canonical_code(error)
        }
        Read::Output(_) => Code::OutputFailure,
        Read::Evaluation(_) | Read::Meaning(AnalyzeMeaningError::Utf8(_)) => Code::RuntimeInvariant,
        Read::SourceTarget(error) => match error.as_ref() {
            fsl_replay::value_check::ValueCheckSelection::Stopped(stop) => {
                fsl_replay_base::shared_wire::diagnostic::stop_catalog(stop).0
            }
            fsl_replay::value_check::ValueCheckSelection::Fault(_) => Code::RuntimeInvariant,
            fsl_replay::value_check::ValueCheckSelection::MissingNode => Code::UnsupportedConstruct,
            fsl_replay::value_check::ValueCheckSelection::NoForm => Code::InvalidResult,
        },
        Read::PackageTarget(error) => match error.as_ref() {
            fsl_replay::value_check::PackageSelection::Selection(
                fsl_replay::value_check::ValueCheckSelection::Stopped(stop),
            ) => fsl_replay_base::shared_wire::diagnostic::stop_catalog(stop).0,
            fsl_replay::value_check::PackageSelection::Selection(
                fsl_replay::value_check::ValueCheckSelection::Fault(_),
            ) => Code::RuntimeInvariant,
            fsl_replay::value_check::PackageSelection::Selection(
                fsl_replay::value_check::ValueCheckSelection::NoForm,
            ) => Code::InvalidResult,
            fsl_replay::value_check::PackageSelection::Selection(
                fsl_replay::value_check::ValueCheckSelection::MissingNode,
            )
            | fsl_replay::value_check::PackageSelection::UnresolvedRequirementHolder => {
                Code::UnsupportedConstruct
            }
            fsl_replay::value_check::PackageSelection::Unread(failure) => failure
                .stop()
                .map_or(Code::UnsupportedConstruct, |stop| {
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).0
                }),
        },
        Read::Json(_)
        | Read::Context(_)
        | Read::Item(_)
        | Read::Identity(_)
        | Read::InductionCertificate(_) => Code::InvalidResult,
    }
}

fn replay_read_stop_catalog(stop: &fsl_replay_base::outcome::Stop) -> (Code, &'static str) {
    use filament_semantic_value::catalog::CatalogCoded;
    use fsl_replay_base::outcome::Stop;

    match stop {
        Stop::Cancelled(cause) => (Code::Cancelled, cancel_cause_name(*cause)),
        Stop::Stopped(record) => {
            fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record)
        }
        Stop::Limit(limit) => (Code::StageLimitExceeded, limit.catalog_code().cause()),
    }
}

#[implements("FR-621-AC-35")]
fn recording_canonical_code(error: &filament_canonical::Error) -> Code {
    match error {
        filament_canonical::Error::Limit(_) => Code::StageLimitExceeded,
        filament_canonical::Error::Allocation { .. } => Code::ResourceExhausted,
        _ => Code::RuntimeInvariant,
    }
}

#[implements("FR-621-AC-34")]
fn recording_canonical_read_code(error: &filament_canonical::ReadError) -> Code {
    use filament_canonical::ReadError;
    match error {
        ReadError::Limit(_) => Code::StageLimitExceeded,
        ReadError::Allocation { .. } | ReadError::ReservationDenied { .. } => {
            Code::ResourceExhausted
        }
        ReadError::Malformed { .. }
        | ReadError::NumberOutOfRange { .. }
        | ReadError::DuplicateName { .. } => Code::InvalidResult,
        // AdmissionDenied without the original native owner must not invent its limit.
        _ => Code::RuntimeInvariant,
    }
}

#[implements("FR-621-AC-36")]
fn recording_read_cause(error: &AnalyzeReadError) -> Option<&'static str> {
    use analyze::AnalyzeMeaningError;
    use AnalyzeReadError as Read;
    match error {
        Read::Stopped(stop) => {
            Some(fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).1)
        }
        Read::ReplayStopped(stop) => Some(replay_read_stop_catalog(stop).1),
        Read::RecordingPreparation(failure) => Some(
            failure
                .native_prefix()
                .map(|native| {
                    fsl_analyze::protocol_analysis::recording::RecordingRefusal::native_prefix_code(
                        native,
                    )
                    .cause()
                })
                .unwrap_or("established-invariant-broken"),
        ),
        Read::NativePrefix(native) => Some(
            fsl_analyze::protocol_analysis::recording::RecordingRefusal::native_prefix_code(native)
                .cause(),
        ),
        Read::NativeJoin(native) => native.limit().map(|limit| limit.kind().catalog_cause()),
        Read::Outcome(fsl_replay::OutcomeReadError::Recording { cause, .. }) => {
            Some(cause.as_str())
        }
        Read::Record(error) => Some(error.cause.as_str()),
        Read::Assignments(error) => Some(error.catalog().1),
        Read::Request(error) => Some(error.cause.as_str()),
        Read::Unsupported(_) | Read::Meaning(AnalyzeMeaningError::Unavailable) => {
            Some("not-yet-implemented")
        }
        Read::Evaluation(_) | Read::Meaning(AnalyzeMeaningError::Utf8(_)) => {
            Some("established-invariant-broken")
        }
        Read::Cancelled(_)
        | Read::Limit { .. }
        | Read::ReplayLimit
        | Read::Output(_)
        | Read::Canonical(_)
        | Read::CanonicalRead(_)
        | Read::Meaning(AnalyzeMeaningError::Canonical(_)) => None,
        Read::Outcome(fsl_replay::OutcomeReadError::Canonical(error)) => {
            match recording_canonical_read_code(error) {
                Code::InvalidResult => Some("invalid-value"),
                _ => None,
            }
        }
        Read::Outcome(
            fsl_replay::OutcomeReadError::Encoding(_)
            | fsl_replay::OutcomeReadError::SchemaDefinition(_),
        ) => Some("established-invariant-broken"),
        Read::Outcome(
            fsl_replay::OutcomeReadError::Schema(_)
            | fsl_replay::OutcomeReadError::Member { .. }
            | fsl_replay::OutcomeReadError::Diagnostics(_),
        )
        | Read::Json(_)
        | Read::Context(_)
        | Read::Item(_)
        | Read::InductionCertificate(_)
        | Read::Identity(_) => Some("invalid-value"),
        Read::SourceTarget(error)
            if let fsl_replay::value_check::ValueCheckSelection::Stopped(stop) = error.as_ref() =>
        {
            Some(fsl_replay_base::shared_wire::diagnostic::stop_catalog(stop).1)
        }
        Read::PackageTarget(error)
            if let fsl_replay::value_check::PackageSelection::Selection(
                fsl_replay::value_check::ValueCheckSelection::Stopped(stop),
            ) = error.as_ref() =>
        {
            Some(fsl_replay_base::shared_wire::diagnostic::stop_catalog(stop).1)
        }
        Read::PackageTarget(error)
            if let fsl_replay::value_check::PackageSelection::Unread(failure) = error.as_ref() =>
        {
            failure.stop().map_or(Some("not-yet-implemented"), |stop| {
                Some(fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).1)
            })
        }
        Read::SourceTarget(_) | Read::PackageTarget(_) => match recording_read_code(error) {
            Code::RuntimeInvariant => Some("established-invariant-broken"),
            Code::UnsupportedConstruct => Some("not-yet-implemented"),
            _ => Some("invalid-value"),
        },
    }
}

fn recording_canonical_read_details(
    error: &filament_canonical::ReadError,
) -> serde_json::Map<String, serde_json::Value> {
    use filament_canonical::ReadError as E;
    use serde_json::{json, Map};
    match error {
        E::Limit(limit) => recording_canonical_limit_details(limit),
        E::Malformed { offset, .. } => Map::from_iter([("offset".to_owned(), json!(offset))]),
        E::NumberOutOfRange {
            pointer,
            lexeme,
            offset,
        } => Map::from_iter([
            ("pointer".to_owned(), json!(pointer)),
            ("value".to_owned(), json!(lexeme)),
            ("offset".to_owned(), json!(offset)),
        ]),
        E::DuplicateName { pointer, offset } => Map::from_iter([
            ("pointer".to_owned(), json!(pointer)),
            ("offset".to_owned(), json!(offset)),
        ]),
        E::Allocation { requested } | E::ReservationDenied { requested } => {
            Map::from_iter([("requested".to_owned(), json!(requested))])
        }
        _ => Map::new(),
    }
}

#[implements("FR-621-AC-35", "FR-621-AC-36")]
fn recording_native_prefix_encoding_limit(
    error: &fsl_replay::NativeProtocolPrefixRefusal,
) -> Option<&fsl_foundation::diagnostic::LimitExceeded> {
    use fsl_eval::simulation::model::{ModelKeyError as Key, ModelKeyExpansionError as Expansion};
    use fsl_foundation::diagnostic::EncodingRefusal;
    use fsl_replay::NativeProtocolPrefixRefusal as Prefix;
    match error {
        Prefix::Key(Key::Encoding(EncodingRefusal::Limit(limit)))
        | Prefix::Expansion(Expansion::Key(Key::Encoding(EncodingRefusal::Limit(limit)))) => {
            Some(limit)
        }
        _ => None,
    }
}

#[implements("FR-621-AC-35", "FR-621-AC-36")]
fn recording_native_prefix_details(
    error: &fsl_replay::NativeProtocolPrefixRefusal,
) -> serde_json::Map<String, serde_json::Value> {
    use fsl_eval::simulation::model::{ModelKeyError as Key, ModelKeyExpansionError as Expansion};
    use fsl_foundation::diagnostic::EncodingRefusal;
    use fsl_replay::NativeProtocolPrefixRefusal as Prefix;
    use serde_json::{json, Map, Value};
    if let Some(limit) = recording_native_prefix_encoding_limit(error) {
        return package_read_limit_details(limit, None);
    }
    match error {
        Prefix::JsonRead(error) => recording_canonical_read_details(error),
        Prefix::NumberHintMismatch { pointer } => {
            Map::from_iter([("pointer".to_owned(), json!(pointer))])
        }
        Prefix::Stopped { stop, .. } => kernel_stop_details(stop),
        Prefix::Key(Key::Stopped(record))
        | Prefix::Expansion(Expansion::Key(Key::Stopped(record))) => stop_record_details(record),
        Prefix::Key(Key::Encoding(EncodingRefusal::Allocation { requested }))
        | Prefix::Expansion(Expansion::Key(Key::Encoding(EncodingRefusal::Allocation {
            requested,
        }))) => Map::from_iter([("requested".to_owned(), json!(requested))]),
        Prefix::Expansion(Expansion::Expansion(stop)) => {
            let mut fields = Map::new();
            if let Some(requested) = stop.allocation_requested() {
                fields.insert("requested".to_owned(), json!(requested));
            }
            if let Some(limit) = stop.limit() {
                fields.insert("resource".to_owned(), json!(limit.limit_name()));
            }
            fields
        }
        Prefix::Fault(invariant) => Map::from_iter([(
            "invariant".to_owned(),
            Value::String((*invariant).to_owned()),
        )]),
        _ => Map::new(),
    }
}

/// The portable details of a configured stop. Interruptions keep their
/// command-specific cancellation details.
fn stop_record_details(
    record: &fsl_foundation::stop_record::StopRecord,
) -> serde_json::Map<String, serde_json::Value> {
    if fsl_foundation::stop_record::is_interruption(record) {
        if let Some(stop) = fsl_eval::simulation::kernel_stop(record) {
            return kernel_stop_details(&stop);
        }
    }
    package_read_stop_details(record, None)
}

/// The outcome diagnostic's details for a kernel stop: the portable stop
/// record when the stop has one, else the stop's own typed fields.
#[implements("FR-286-AC-21")]
fn kernel_stop_record_details(
    stop: &filament_exact::Stop,
) -> serde_json::Map<String, serde_json::Value> {
    kernel_record(stop).map_or_else(
        |_| kernel_stop_details(stop),
        |record| package_read_stop_details(&record, None),
    )
}

#[implements("FR-621-AC-35")]
fn recording_canonical_limit_details(
    limit: &filament_canonical::LimitExceeded,
) -> serde_json::Map<String, serde_json::Value> {
    serde_json::Map::from_iter([
        (
            "resource".to_owned(),
            serde_json::json!(limit.kind.to_string()),
        ),
        (
            "bound".to_owned(),
            serde_json::json!(limit.bound.to_string()),
        ),
        (
            "actual".to_owned(),
            serde_json::json!(limit.required.to_string()),
        ),
    ])
}

/// Failed command with its typed cause.
#[derive(Debug, thiserror::Error)]
#[error("{cause}")]
pub struct RunError {
    operation: fsl_replay::Operation,
    recording_retained: Option<analyze::persisted::RetainedRecordingResult>,
    /// Original typed failure.
    #[source]
    pub cause: RunCause,
    /// Sources admitted while producing this failure (FR-865).
    pub sources: crate::Sources,
}

/// The typed cause for native source-header selections rejected by command.
#[implements("FR-027-AC-7", "FR-110-AC-2")]
fn native_header_selection_cause(code: Code) -> Option<&'static str> {
    match code {
        Code::UnknownLanguage | Code::UnknownEdition => Some("unsupported-selection"),
        _ => None,
    }
}

impl RunError {
    /// Bind the producing operation to its typed failure and admitted sources.
    #[implements("FR-287-AC-15")]
    pub fn new(operation: fsl_replay::Operation, cause: RunCause, sources: crate::Sources) -> Self {
        Self {
            operation,
            cause,
            sources,
            recording_retained: None,
        }
    }

    #[implements("FR-287-AC-15")]
    fn unlocated(operation: fsl_replay::Operation, cause: RunCause) -> Box<Self> {
        Box::new(Self::new(operation, cause, crate::Sources::default()))
    }

    /// Sources admitted while producing this failure (FR-865).
    pub fn sources(&self) -> &crate::Sources {
        &self.sources
    }

    /// Settled requirement items retained when the call's publication stopped.
    pub fn requirements(&self) -> Option<&RequirementResults> {
        match &self.cause {
            RunCause::CancelledCallRequirements(retained) => Some(&retained.results),
            _ => None,
        }
    }
    /// The cause's ADR-013 O-16 category (FR-285).
    pub fn category(&self) -> filament_semantic_value::catalog::Category {
        if matches!(
            self.cause,
            RunCause::NativeStop(_)
                | RunCause::MonitorEmissionLimit { .. }
                | RunCause::MonitorEmissionStop { .. }
        ) {
            filament_semantic_value::catalog::Category::Incomplete
        } else {
            self.cause.category()
        }
    }

    /// Project the typed command failure through the core's outcome producers.
    /// Intake failures have no reached compiler stage. This operation reads no
    /// file and never reads back the native result's JSON.
    #[implements("FR-287-AC-15")]
    pub fn outcome_document(&self) -> fsl_replay::OutcomeDocument {
        let document = self.refusal_document().with_empty_lifecycle_members();
        match &self.recording_retained {
            Some(retained) => document.with_retained_recording_items(retained.items().clone()),
            None => document,
        }
    }

    #[ix_trace_rs::string_edge]
    #[implements(
        "FR-621-AC-17",
        "FR-254-AC-17",
        "FR-660-AC-3",
        "FR-286-AC-42",
        "FR-255-AC-51"
    )]
    #[implements("FR-1037-AC-3", "FR-1037-AC-4")]
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    #[implements("FR-286-AC-21", "FR-286-AC-43")]
    #[implements("FR-862-AC-3")]
    #[implements("FR-287-AC-15")]
    #[implements("FR-255-AC-68")]
    #[implements("FSpec-FR-461-AC-1")]
    #[implements("FR-940-AC-83")]
    #[implements("FR-259-AC-7")]
    fn refusal_document(&self) -> fsl_replay::OutcomeDocument {
        use fsl_replay::{OutcomeDiagnostic, OutcomeDocument, OutcomeLocus};

        let operation = self.operation;
        match &self.cause {
            RunCause::ModelBasedPlan(error) => {
                use filament_semantic_value::catalog::CatalogCoded;
                let code = CatalogCoded::catalog_code(error.as_ref());
                let mut fields = serde_json::Map::from_iter(
                    CatalogCoded::catalog_fields(error.as_ref())
                        .unwrap_or_default()
                        .into_iter()
                        .map(|(name, value)| (name.to_owned(), serde_json::Value::String(value))),
                );
                fields.insert(
                    "original".to_owned(),
                    serde_json::Value::String(format!("{error:?}")),
                );
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(code.cause()),
                        code.code(),
                        None,
                        format!("model-based plan failed: {error:?}"),
                    )
                    .with_details(Some(fields)),
                ])
            }
            RunCause::NativeStop(stop) => {
                let (code, cause) =
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
                OutcomeDocument::new(
                    operation,
                    None,
                    filament_semantic_value::catalog::Category::Incomplete,
                )
                .with_diagnostics(vec![OutcomeDiagnostic::new(
                    Some(cause),
                    code.as_str(),
                    None,
                    format!("bounded command operation stopped: {cause}"),
                )
                .with_details(Some(kernel_stop_record_details(stop)))])
            }
            RunCause::InputCancelled { cause, operand } => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(cancel_cause_name(*cause)),
                        Code::Cancelled.as_str(),
                        Some(OutcomeLocus::Input {
                            operand: operand.clone(),
                            member: None,
                            pointer: None,
                        }),
                        "the operation was cancelled during input admission",
                    ),
                ])
            }
            RunCause::PlanTimedPredicate(_)
            | RunCause::PlanTransition(_)
            | RunCause::PlanTransitionIdentity(_)
            | RunCause::PlanEncoding(_)
            | RunCause::PlanStorageCapacity { .. }
            | RunCause::NativeConstruction { .. }
            | RunCause::NativeConstructionShared(_)
            | RunCause::NativeConstructionRetained(_) => self.native_refusal_document(),
            RunCause::ClauseOutput(_) if let Some(original) = self.cause.codec_failure() => {
                let code = original.catalog().0;
                OutcomeDocument::new(operation, None, code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::from_cause_codec_error(original)])
            }
            RunCause::Spine(failure) => OutcomeDocument::new(
                operation,
                Some(failure.refusal.stage().into()),
                self.category(),
            )
            .with_diagnostics(failure.refusal.outcome_diagnostics()),
            RunCause::SpineInputLocus { failure, locus } => OutcomeDocument::new(
                operation,
                Some(failure.refusal.stage().into()),
                self.category(),
            )
            .with_diagnostics(
                failure
                    .refusal
                    .outcome_diagnostics()
                    .into_iter()
                    .map(|diagnostic| diagnostic.with_locus(Some(locus.as_ref().clone())))
                    .collect(),
            ),
            RunCause::CallSite(refusal) => OutcomeDocument::new(
                operation,
                Some(fsl_replay::OutcomeStage::I1),
                self.category(),
            )
            .with_diagnostics(vec![OutcomeDiagnostic::from_call_site_refusal(refusal)]),
            RunCause::SpineRun(refusal) => match cause::i2_read_stop_details(refusal) {
                Some(details) => OutcomeDocument::new(operation, None, self.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        Some("input-bytes-exceeded"),
                        Code::StageLimitExceeded.as_str(),
                        None,
                        self.to_string(),
                    )
                    .with_details(Some(details))]),
                None => OutcomeDocument::from_run_refusal(operation, refusal),
            },
            RunCause::CancelledCallRequirements(retained) => {
                OutcomeDocument::from_run_refusal(operation, &retained.refusal)
                    .with_requirement_items(
                        retained.category,
                        retained.entries.clone(),
                        retained.registry.clone(),
                    )
            }
            RunCause::AnalyzeRefused(refusal) => refusal.document_for(operation),
            RunCause::RecordingResultRead(error) => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        recording_read_cause(error),
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(recording_read_details(error))),
                ])
            }
            RunCause::AnalyzeOutcomeRead(error) => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        recording_read_cause(error),
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(recording_read_details(error))),
                ])
            }
            RunCause::MonitorRefused(refusal) => refusal.document(),
            RunCause::MonitorPreparation(refusal) => {
                let limit = refusal.exceeded();
                let locus = match limit.locus().map(outcome_locus).transpose() {
                    Ok(locus) => locus,
                    Err(cause) => return RunError::unlocated(operation, cause).refusal_document(),
                };
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(limit.kind().catalog_cause()),
                        Code::StageLimitExceeded.as_str(),
                        locus,
                        refusal.to_string(),
                    )
                    .with_details(Some(package_read_limit_details(limit, None))),
                ])
            }
            RunCause::Replay(failure) => failure.refusal_document(),
            RunCause::ReplayOutput {
                error,
                row_position,
            } => OutcomeDocument::from_replay_output_failure(*row_position, error),
            RunCause::Source(failure) => OutcomeDocument::new(operation, None, self.category())
                .with_diagnostics(vec![fsl_replay::spine::from_source_diagnostic(
                    &failure.diagnostic,
                )]),
            RunCause::ModelUnit(failure) => OutcomeDocument::new(
                operation,
                Some(fsl_replay::OutcomeStage::I1),
                self.category(),
            )
            .with_diagnostics(vec![model_unit_outcome_diagnostic(&failure.diagnostic)]),
            RunCause::ModelPackageInput(refusal) => OutcomeDocument::new(
                operation,
                Some(fsl_replay::OutcomeStage::I1),
                self.category(),
            )
            .with_diagnostics(vec![OutcomeDiagnostic::new(
                Some(refusal.cause.as_str()),
                refusal.code.as_str(),
                None,
                refusal.detail.clone(),
            )
            .with_selection(
                fsl_replay::outcome::hint::MissingSelection::of_model_refusal(refusal),
            )]),
            RunCause::UnitIntake(refusal) => OutcomeDocument::new(
                operation,
                Some(fsl_replay::OutcomeStage::I1),
                self.category(),
            )
            .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
                refusal.cause.cause(),
                refusal.cause.code().as_str(),
                None,
                self.to_string(),
            )
            .with_details(Some(serde_json::Map::from_iter([
                (
                    "alias".to_owned(),
                    serde_json::Value::String(refusal.alias.clone()),
                ),
                (
                    "identity".to_owned(),
                    serde_json::Value::String(refusal.identity.clone()),
                ),
            ])))]),
            RunCause::PackageReadStopped {
                record, pointer, ..
            } => OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                OutcomeDiagnostic::new(
                    Some(record.cause.as_str()),
                    Code::StageLimitExceeded.as_str(),
                    None,
                    self.outcome_message(),
                )
                .with_details(Some(package_read_stop_details(record, pointer.as_deref()))),
            ]),
            RunCause::PackageReadLimit { limit, pointer, .. } => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(limit.kind().catalog_cause()),
                        Code::StageLimitExceeded.as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(package_read_limit_details(limit, pointer.as_deref()))),
                ])
            }
            RunCause::NativeJoinLimit { limit, .. } => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(limit.kind().catalog_cause()),
                        Code::StageLimitExceeded.as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(package_read_limit_details(limit, None))),
                ])
            }
            RunCause::MonitorEmissionLimit { limit, locus } => {
                OutcomeDocument::new(
                    operation,
                    Some(fsl_replay::OutcomeStage::S4),
                    self.category(),
                )
                .with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(limit.kind().catalog_cause()),
                        Code::StageLimitExceeded.as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(monitor_emission_limit_details(limit, *locus))),
                ])
            }
            RunCause::MonitorEmissionStop { stop } => {
                let (code, cause) =
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
                let last_stage = (!matches!(stop, filament_exact::Stop::Cancelled { .. }))
                    .then_some(fsl_replay::OutcomeStage::S4);
                let message = if matches!(stop, filament_exact::Stop::Cancelled { .. }) {
                    "monitor package emission cancelled"
                } else {
                    "monitor package emission stopped"
                };
                OutcomeDocument::new(operation, last_stage, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(Some(cause), code.as_str(), None, message)
                        .with_details(Some(kernel_stop_details(stop))),
                ])
            }
            RunCause::SynthesisSnapshot { file, record } => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    plan_synthesis::snapshot_diagnostic(file, record, || self.to_string()),
                ])
            }
            RunCause::SynthesisUnsupported {
                diagnostic,
                feature,
                declaration,
                profile,
            } => {
                let details = feature
                    .as_ref()
                    .zip(declaration.as_ref())
                    .zip(profile.as_ref())
                    .map(|((feature, declaration), profile)| {
                        serde_json::Map::from_iter([
                            ("feature".to_owned(), serde_json::json!(feature)),
                            ("declaration".to_owned(), serde_json::json!(declaration)),
                            ("profile".to_owned(), serde_json::json!(profile)),
                        ])
                    });
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some("not-yet-implemented"),
                        Code::UnsupportedConstruct.as_str(),
                        Some(OutcomeLocus::Located {
                            file: diagnostic.path.clone(),
                            span: diagnostic.span,
                        }),
                        diagnostic.message.clone(),
                    )
                    .with_details(details),
                ])
            }
            RunCause::Native(diagnostic) => {
                let projected = if let Some(cause) = diagnostic.identity_cause() {
                    let source = fsl_cst::diagnostic::source_refusal(
                        fsl_foundation::source::SourceReadRefusal {
                            cause,
                            error: fsl_foundation::source::SourceReadError {
                                source: diagnostic.source.clone(),
                                path: diagnostic.path.clone(),
                                region: None,
                                message: diagnostic.message.clone(),
                            },
                        },
                        0,
                    );
                    fsl_replay::spine::from_source_diagnostic(&source)
                } else {
                    OutcomeDiagnostic::new(
                        native_header_selection_cause(diagnostic.code),
                        diagnostic.code.as_str(),
                        Some(OutcomeLocus::Located {
                            file: diagnostic.path.clone(),
                            span: diagnostic.span,
                        }),
                        diagnostic.message.clone(),
                    )
                };
                OutcomeDocument::new(operation, None, self.category())
                    .with_diagnostics(vec![projected])
            }
            RunCause::ExportMapper { .. } | RunCause::ExportOutput { .. } => OutcomeDocument::new(
                operation,
                Some(fsl_replay::OutcomeStage::S4),
                self.category(),
            )
            .with_diagnostics(vec![OutcomeDiagnostic::new(
                matches!(self.cause, RunCause::ExportOutput { .. }).then_some("output-failure"),
                self.cause.code().as_str(),
                None,
                self.outcome_message(),
            )]),
            RunCause::ExportRequest { path, cause, .. }
            | RunCause::PlanRequest { path, cause, .. }
            | RunCause::SynthesisRequest { path, cause, .. }
            | RunCause::ModelBasedTestRequest { path, cause, .. } => {
                let last_stage = match &self.cause {
                    RunCause::SynthesisRequest { last_stage, .. } => *last_stage,
                    _ => None,
                };
                OutcomeDocument::new(operation, last_stage, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(*cause),
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(output::request_member_details(&self.cause, path))),
                ])
            }
            RunCause::MissingMembers { .. } | RunCause::FormatNotRead { .. } => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        None,
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(self.cause.request_details()),
                ])
            }
            RunCause::ExportProtocolRequest { path, .. } => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        None,
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(serde_json::Map::from_iter([(
                        "path".to_owned(),
                        serde_json::Value::String(path.clone()),
                    )]))),
                ])
            }
            RunCause::ClauseRequest { member, .. } if member == "/request/target" => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        None,
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(serde_json::Map::from_iter([(
                        "path".to_owned(),
                        serde_json::Value::String(member.clone()),
                    )]))),
                ])
            }
            RunCause::MonitorTargetRequest { .. } => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        None,
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(serde_json::Map::from_iter([(
                        "path".to_owned(),
                        serde_json::Value::String("/request/target".to_owned()),
                    )]))),
                ])
            }
            RunCause::ClauseRequest { member, .. }
                if member.starts_with("/call/arguments/")
                    || member == "/call/relationships"
                    || member.starts_with("/call/relationships/")
                    || member.starts_with("/call/snapshot/relationships/") =>
            {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        None,
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(serde_json::Map::from_iter([(
                        "path".to_owned(),
                        serde_json::Value::String(member.clone()),
                    )]))),
                ])
            }
            RunCause::PlanOutputAdmission(failure)
            | RunCause::AnalyzeAccounting(
                fsl_replay::outcome::accounting::AccountingError::OutputAdmission(failure),
            ) => {
                let (code, cause) = fsl_replay::output_admission_catalog(failure);
                OutcomeDocument::new(operation, None, code.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(Some(cause), code.as_str(), None, "output admission")
                        .with_output_admission_details(failure),
                ])
            }
            RunCause::AnalyzeAccounting(original) => {
                let cause = match original {
                    fsl_replay::outcome::accounting::AccountingError::WarningStorageOverflow => {
                        Some("reservation-size-overflow")
                    }
                    fsl_replay::outcome::accounting::AccountingError::OutputOwnerRequired => None,
                    _ => None,
                };
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        cause,
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    ),
                ])
            }
            RunCause::AnalyzeComposition(refusal) => {
                let (cause, details) = match refusal.as_ref() {
                    fsl_analyze::analyze::document::CompositionSettlementRefusal::Request(
                        request,
                    ) => {
                        let details = match request.as_ref() {
                            fsl_replay::planner::RequestRefusal::Cancelled(cause) => {
                                Some(kernel_stop_details(
                                    &filament_exact::Stop::Cancelled { cause: *cause },
                                ))
                            }
                            fsl_replay::planner::RequestRefusal::Stopped { stop, .. } => {
                                Some(kernel_stop_details(stop))
                            }
                            _ => None,
                        };
                        (Some(request.cause()), details)
                    }
                    _ => (None, None),
                };
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        cause,
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(details),
                ])
            }
            RunCause::AnalyzeEmission(
                fsl_analyze::analyze::GraphUnavailable::EmitRefused(refusal),
            ) if let fsl_package::EmitRefusal::Cancelled { cause } = refusal.as_ref() => {
                let stop = filament_exact::Stop::Cancelled { cause: *cause };
                let (code, _) = fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(&stop);
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(cancel_cause_name(*cause)),
                        code.as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(kernel_stop_details(&stop))),
                ])
            }
            RunCause::Io { .. }
            | RunCause::Json(_)
            | RunCause::ClauseRequest { .. }
            | RunCause::RequiresDirectory { .. }
            | RunCause::IntegerDivisionLaw { .. }
            | RunCause::TransferSelection { .. }
            | RunCause::TlCorrespondence { .. }
            | RunCause::TlClause { .. }
            | RunCause::TlSubject(_)
            | RunCause::TlFault(_)
            | RunCause::ClocksGivenTwice
            | RunCause::OutputGivenTwice
            | RunCause::OverrideUnapplied { .. }
            | RunCause::OutputExists { .. }
            | RunCause::Output(_)
            | RunCause::ClauseOutput(_)
            | RunCause::Limit(_)
            | RunCause::Identifier { .. }
            | RunCause::CompleteSelection(_)
            | RunCause::ExtractionRequiresRun
            | RunCause::ExtractionPackageConflict
            | RunCause::ExtractionClauseCount { .. }
            | RunCause::EmptyCompileProgram
            | RunCause::Libraries(_)
            | RunCause::ExtensionCatalog(_)
            | RunCause::UnknownExtensionCapability(_)
            | RunCause::CompleteRunSelection(_)
            | RunCause::AnalyzeRequest { .. }
            | RunCause::AnalyzeEmission(_)
            | RunCause::ProveRequest { .. }
            | RunCause::AnalyzeUniverse(_)
            | RunCause::AnalyzeFault
            | RunCause::MonitorFault
            | RunCause::ReplayRequest(_)
            | RunCause::ReplayBytes { .. }
            | RunCause::UnknownRequirementClaim { .. }
            | RunCause::TemporalCorrection(_)
            | RunCause::ItemsFault => OutcomeDocument::new(operation, None, self.category())
                .with_diagnostics(vec![OutcomeDiagnostic::new(
                    match &self.cause {
                        RunCause::IntegerDivisionLaw { .. } => Some("unsupported-selection"),
                        RunCause::UnknownExtensionCapability(_) => Some("unknown-feature"),
                        RunCause::AnalyzeEmission(cause) => cause.cause(),
                        _ => None,
                    },
                    self.cause.code().as_str(),
                    None,
                    self.outcome_message(),
                )]),
            RunCause::AnalyzeMemory { .. } => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some("invalid-value"),
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    ),
                ])
            }
            #[cfg(feature = "filament-extraction")]
            RunCause::ExtractionFailure { stage, details, .. } => {
                let mut details = details.clone();
                details.insert(
                    "stage".to_owned(),
                    serde_json::Value::String(
                        match stage {
                            ExtractionFailureStage::Selection => "selection",
                            ExtractionFailureStage::Quire => "quire",
                        }
                        .to_owned(),
                    ),
                );
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        None,
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(details)),
                ])
            }
            RunCause::AnalyzePackage { cause, pointer, .. } => {
                let code = self.cause.code();
                let cause = cause
                    .as_deref()
                    .or((code == Code::MissingImport).then_some("missing-selection"));
                let diagnostic =
                    OutcomeDiagnostic::new(cause, code.as_str(), None, self.outcome_message())
                        .with_selection(
                            (code == Code::MissingImport && cause == Some("missing-selection"))
                                .then_some(
                                    fsl_replay::outcome::hint::MissingSelection::PackageReference,
                                ),
                        );
                // Manifest and strict-reader refusals retain their original pointer.
                let diagnostic = match pointer {
                    Some(pointer) => diagnostic.with_details(Some(serde_json::Map::from_iter([(
                        "path".to_owned(),
                        serde_json::Value::String(pointer.clone()),
                    )]))),
                    _ => diagnostic,
                };
                OutcomeDocument::new(operation, None, self.category())
                    .with_diagnostics(vec![diagnostic])
            }
            RunCause::AnalyzeNotYetImplemented { locus, item, .. } => {
                self.unsupported_selection(locus.as_deref(), item.as_deref())
            }
            RunCause::AnalyzeAmbiguousTimedPrecondition { .. }
            | RunCause::AnalyzeAmbiguousTimedPostcondition { .. } => {
                let cause = match &self.cause {
                    RunCause::AnalyzeAmbiguousTimedPrecondition { .. } => {
                        "ambiguous-timed-precondition"
                    }
                    _ => "ambiguous-timed-postcondition",
                };
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(cause),
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    ),
                ])
            }
            #[cfg(feature = "filament-extraction")]
            RunCause::InvalidQuireContext { .. } => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        None,
                        self.cause.code().as_str(),
                        None,
                        self.outcome_message(),
                    ),
                ])
            }
        }
    }

    #[implements("FR-940-AC-83")]
    fn unsupported_selection(
        &self,
        locus: Option<&str>,
        item: Option<&fsl_analyze::analyze::document::PendingPackageItem>,
    ) -> fsl_replay::OutcomeDocument {
        use fsl_replay::{OutcomeDiagnostic, OutcomeDocument, OutcomeLocus};
        let diagnostic = OutcomeDiagnostic::new(
            Some("not-yet-implemented"),
            self.cause.code().as_str(),
            locus.map(|occurrence| OutcomeLocus::Occurrence {
                occurrence: occurrence.to_owned(),
            }),
            self.outcome_message(),
        );
        let document = OutcomeDocument::new(self.operation, None, self.category())
            .with_diagnostics(vec![diagnostic]);
        match item {
            Some(item) => document.with_items(vec![item.outcome()]),
            None => document,
        }
    }

    fn outcome_message(&self) -> String {
        match &self.cause {
            RunCause::Limit(
                kind @ (IntakeLimitKind::RequestBytes { maximum }
                | IntakeLimitKind::DependentBytes { maximum }
                | IntakeLimitKind::FixedRequestBytes { maximum }
                | IntakeLimitKind::FixedDependentBytes { maximum }),
            ) => match intake_options::for_stop(self.operation, &self.cause) {
                Some(option) => format!("{kind} limit {maximum} exceeded; raise {option}"),
                None => format!("{kind} limit {maximum} exceeded"),
            },
            RunCause::Limit(IntakeLimitKind::SelectedFiles {
                category,
                requested,
                remaining,
                maximum,
            }) => {
                format!(
                    "selected files limit {maximum} exceeded: {} requested {requested}, remaining {remaining}",
                    category.as_str()
                )
            }
            _ => self.to_string(),
        }
    }

    /// JSON error with original stage/code and available source/reference details.
    pub fn value(&self) -> std::result::Result<serde_json::Value, serde_json::Error> {
        output::error(self, false)
    }

    /// JSON error for an artifact command, retaining its exact request
    /// identity and refusal/incomplete status.
    pub fn artifact_value(&self) -> std::result::Result<serde_json::Value, serde_json::Error> {
        output::error(self, true)
    }
}

/// Read ceiling for check's source: the fixed intake ceiling, raised to the
/// S1 limit so `s1.input_bytes` is always the bound that refuses.
fn check_source_read_ceiling(s1_source_bytes: usize) -> usize {
    TOTAL_BYTES.max(s1_source_bytes)
}

/// The run's stop for a kernel stop that ended a route: a cancellation or
/// deadline as [`fsl_replay::spine::RunRefusal::Cancelled`], a value,
/// storage, search or live-frame bound as the portable record `record`
/// builds, and an allocation failure with its requested size. A stop is
/// never a fault and never a verdict; only a semantic or capacity stop, which
/// a route root never returns as a stop, breaks the route's invariant.
pub(super) fn stop_cause(
    stop: filament_exact::Stop,
    record: impl FnOnce(
        filament_exact::Stop,
    ) -> std::result::Result<
        Box<fsl_foundation::stop_record::StopRecord>,
        fsl_foundation::stop_record::NotAStop,
    >,
) -> RunCause {
    use filament_exact::{PhysicalStop, Stop};
    use fsl_replay::spine::RunRefusal;
    let refusal = match stop {
        Stop::Cancelled { cause } => RunRefusal::Cancelled(cause),
        other => match record(other) {
            Ok(record) => RunRefusal::Stopped(record),
            Err(fsl_foundation::stop_record::NotAStop(Stop::Physical(
                PhysicalStop::Allocation { requested_bytes },
            ))) => {
                return RunCause::NativeConstruction {
                    requested: requested_bytes,
                    location: None,
                }
            }
            Err(_) => RunRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
                "command-route",
                "a-route-stop-is-a-bound-or-an-interruption",
            )),
        },
    };
    RunCause::SpineRun(Box::new(refusal))
}

/// Spell a retained diagnostic locus at the outcome publication boundary.
fn outcome_locus(locus: &fsl_foundation::diagnostic::Locus) -> Result<fsl_replay::OutcomeLocus> {
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        &filament_exact::Cancel::new(),
    );
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    fsl_replay::OutcomeLocus::of(locus, exec.bounds(), exec.storage().budget())
        .map_err(|stop| stop_cause(stop, |stop| exec.stop_record(stop)))
}

/// The run's stop for the portable `record` a lower layer already built.
pub(super) fn stopped(record: Box<fsl_foundation::stop_record::StopRecord>) -> RunCause {
    RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Stopped(record)))
}

/// The run's stop for a strict package read's kernel stop: a storage stop
/// names the read's own setting, whatever setting the route's storage has.
#[implements("FR-255-AC-51")]
pub(super) fn package_read_stop_cause(stop: filament_exact::Stop) -> RunCause {
    stop_cause(stop, |stop| {
        fsl_foundation::stop_record::StopRecord::from_kernel(
            stop,
            fsl_foundation::Setting::I2ReadStorageBytes.name(),
        )
        .map(Box::new)
    })
}

/// The stage limit a denied native-join charge reached (FR-255): the join owner
/// has the one setting `i2.native_join_storage`. `None` for a stop that is no
/// storage denial.
#[implements("FR-255-AC-18", "FR-255-AC-66")]
pub(super) fn native_join_limit(
    stop: &filament_exact::Stop,
) -> Option<fsl_foundation::diagnostic::LimitExceeded> {
    fsl_foundation::diagnostic::LimitExceeded::of_storage_stop(
        fsl_foundation::Setting::I2NativeJoinStorage,
        stop,
    )
}

/// The run's cause for a stop met while reading or joining native witnesses on
/// the join owner: a denied charge is the stage limit it reached, and any
/// other stop keeps its kernel form.
#[implements("FR-255-AC-66")]
#[ix_trace_rs::string_edge]
pub(super) fn native_join_stop(stop: filament_exact::Stop) -> RunCause {
    match native_join_limit(&stop) {
        Some(limit) => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::StageLimitExceeded,
            cause: Some(limit.kind().catalog_cause().to_owned()),
            pointer: None,
            message: format!("stage_limit_exceeded: {}: {limit}", limit.setting()),
        },
        None => RunCause::NativeStop(stop),
    }
}

/// [`stop_cause`] with the portable record of `ctx`, the route's evaluator
/// context, which fills the location, call stack and steps it holds.
pub(super) fn ctx_stop(
    ctx: &fsl_eval::context::EvalContext<'_>,
    stop: filament_exact::Stop,
) -> RunCause {
    stop_cause(stop, |stop| ctx.portable_stop(stop, None))
}

/// Preserve an evaluator call's canonical FR-286 record through the command
/// refusal boundary.
pub(super) fn ctx_stop_record(record: fsl_foundation::stop_record::StopRecord) -> RunCause {
    RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Stopped(Box::new(
        record,
    ))))
}

fn poll_cancel(cancel: &filament_exact::Cancel) -> Result<()> {
    if let Some(cause) = cancel.cause() {
        return Err(RunCause::SpineRun(Box::new(
            fsl_replay::spine::RunRefusal::Cancelled(cause),
        )));
    }
    Ok(())
}

fn cancel_cause_name(cause: filament_exact::CancelCause) -> &'static str {
    match cause {
        filament_exact::CancelCause::Requested => "requested",
        filament_exact::CancelCause::Deadline => "deadline",
    }
}

fn input_cancelled(cause: filament_exact::CancelCause, path: &Path) -> RunCause {
    RunCause::InputCancelled {
        cause,
        operand: path.to_string_lossy().into_owned(),
    }
}

/// Name the operand at the input boundary where cancellation was observed.
fn poll_input_cancel(cancel: &filament_exact::Cancel, path: &Path) -> Result<()> {
    if let Some(cause) = cancel.cause() {
        return Err(input_cancelled(cause, path));
    }
    Ok(())
}

fn read_file_with_cancel(
    path: &Path,
    limit: usize,
    cancel: &filament_exact::Cancel,
) -> Result<Vec<u8>> {
    poll_input_cancel(cancel, path)?;
    let file = File::open(path).map_err(|error| input_io(path, error))?;
    read_opened_input(file, path, limit, cancel)
}

fn input_io(path: &Path, error: io::Error) -> RunCause {
    RunCause::Io {
        path: path.into(),
        error,
    }
}

fn read_opened_input(
    file: File,
    path: &Path,
    limit: usize,
    cancel: &filament_exact::Cancel,
) -> Result<Vec<u8>> {
    let io = |error| input_io(path, error);
    let ceiling = u64::try_from(limit).map_err(|error| io(io::Error::other(error)))?;
    let mut input = file.take(ceiling.saturating_add(1));
    let mut bytes = Vec::new();
    let mut block = [0; 64 * 1024];
    loop {
        poll_input_cancel(cancel, path)?;
        let read = input.read(&mut block).map_err(io)?;
        if read == 0 {
            break;
        }
        bytes.extend_from_slice(&block[..read]);
    }
    poll_input_cancel(cancel, path)?;
    if bytes.len() > limit {
        return Err(RunCause::Limit(IntakeLimitKind::FileBytes));
    }
    Ok(bytes)
}

/// A stopped direct run can inspect a regular file once. If the path changes
/// at open, a nonblocking descriptor check still prevents reading a stream.
fn read_stopped_request(
    path: &Path,
    limit: usize,
    cancel: &filament_exact::Cancel,
) -> Result<Option<Vec<u8>>> {
    use std::os::unix::fs::OpenOptionsExt;

    poll_input_cancel(cancel, path)?;
    if !path.is_file() {
        return Ok(None);
    }
    let io = |error| input_io(path, error);
    let file = File::options()
        .read(true)
        .custom_flags(nix::libc::O_NONBLOCK)
        .open(path)
        .map_err(io)?;
    if !file.metadata().map_err(io)?.is_file() {
        return Ok(None);
    }
    read_opened_input(file, path, limit, cancel).map(Some)
}

struct Intake<'a> {
    directory: &'a Path,
    parser: std::sync::Arc<fsl_cst::ParserContext>,
    remaining: usize,
    maximum: usize,
    dependent_limit: Option<DependentLimit>,
    capture: Option<CaptureBudget>,
    prefetched_observations: std::collections::BTreeMap<String, Vec<u8>>,
    sources: Vec<Source>,
    additional_files: usize,
    cancel: filament_exact::Cancel,
    /// The bounds the intake's readers decode under: the route's value
    /// limits over `cancel`.
    bounds: filament_exact::Bounds,
    /// The storage the intake's readers reserve decoded values from.
    storage: fsl_foundation::exec::StorageOwner,
}

struct CaptureBudget {
    maximum: usize,
    remaining: usize,
}

impl CaptureBudget {
    fn refusal(&self) -> RunCause {
        RunCause::Limit(IntakeLimitKind::DependentBytes {
            maximum: self.maximum,
        })
    }
}

#[derive(Clone, Copy)]
enum DependentLimit {
    Fixed,
    CallerConfigured,
}

impl Intake<'_> {
    fn with_cancel(mut self, cancel: &filament_exact::Cancel) -> Self {
        self.cancel = cancel.clone();
        self.bounds = fsl_replay_spine::route::route_bounds(*self.bounds.limits(), cancel);
        self
    }

    /// The bounds the intake's readers decode under.
    fn bounds(&self) -> &filament_exact::Bounds {
        &self.bounds
    }

    /// The storage the intake's readers reserve decoded values from.
    fn storage(&self) -> &filament_exact::StorageBudget {
        self.storage.budget()
    }

    /// The route-level context of the intake, for a reader that takes one or
    /// for the portable record of a stop it met.
    fn exec(&self) -> fsl_foundation::exec::Exec<'_> {
        fsl_foundation::exec::Exec::route_root(&self.bounds, self.storage.clone())
    }

    /// The run's stop for a kernel stop met while reading the intake's inputs.
    fn stop(&self, stop: filament_exact::Stop) -> RunCause {
        stop_cause(stop, |stop| self.exec().stop_record(stop))
    }
    fn parser_context(&self) -> &fsl_cst::ParserContext {
        &self.parser
    }

    fn additional_file(&mut self) -> Result<()> {
        self.admit_additional_file(FileCategory::Program)
    }

    fn admit_additional_file(&mut self, category: FileCategory) -> Result<()> {
        if self.additional_files == 0 {
            return Err(RunCause::Limit(IntakeLimitKind::SelectedFiles {
                category,
                requested: 1,
                remaining: 0,
                maximum: FILES,
            }));
        }
        self.additional_files -= 1;
        Ok(())
    }
    fn file(&mut self, path: &str, ceiling: usize) -> Result<Vec<u8>> {
        poll_cancel(&self.cancel)?;
        if let Some(bytes) = self.prefetched_observations.remove(path) {
            return Ok(bytes);
        }
        self.bounded_file(path, ceiling)
    }

    fn bounded_file(&mut self, path: &str, ceiling: usize) -> Result<Vec<u8>> {
        let native = ceiling.min(self.remaining);
        let limit = self
            .capture
            .as_ref()
            .map_or(native, |capture| native.min(capture.remaining));
        let bytes = read_file_with_cancel(&self.directory.join(path), limit, &self.cancel)
            .map_err(|cause| match cause {
                RunCause::Limit(IntakeLimitKind::FileBytes) if limit < native => self
                    .capture
                    .as_ref()
                    .expect("capture narrowed the read")
                    .refusal(),
                RunCause::Limit(IntakeLimitKind::FileBytes) => self.dependent_bytes_refusal(),
                cause => cause,
            })?;
        self.admit_dependent_bytes(bytes.len())?;
        if let Some(capture) = &mut self.capture {
            capture.remaining -= bytes.len();
        }
        Ok(bytes)
    }

    fn dependent_bytes_refusal(&self) -> RunCause {
        RunCause::Limit(match self.dependent_limit {
            Some(DependentLimit::CallerConfigured) => IntakeLimitKind::DependentBytes {
                maximum: self.maximum,
            },
            Some(DependentLimit::Fixed) => IntakeLimitKind::FixedDependentBytes {
                maximum: self.maximum,
            },
            None => IntakeLimitKind::FileBytes,
        })
    }

    fn admit_dependent_bytes(&mut self, bytes: usize) -> Result<()> {
        self.remaining = self
            .remaining
            .checked_sub(bytes)
            .ok_or_else(|| self.dependent_bytes_refusal())?;
        Ok(())
    }

    fn source(
        &mut self,
        selected: &wire::SourceFile,
        request_member: &str,
    ) -> Result<FormalSource> {
        let identity = selected.identity.bind(request_member)?;
        let bytes = self.file(&selected.file, self.remaining)?;
        self.admit_source(selected, identity, &bytes, self.maximum)
    }

    /// Reads a source under `ceiling` (see `check_source_read_ceiling`) without
    /// charging the intake's budget (check's `dependent_bytes`, FR-866); the stage-1
    /// `s1.input_bytes` ceiling is then enforced by the parse, as in compile.
    fn source_outside_budget(
        &mut self,
        selected: &wire::SourceFile,
        request_member: &str,
        ceiling: usize,
    ) -> Result<FormalSource> {
        let identity = selected.identity.bind(request_member)?;
        let bytes =
            read_file_with_cancel(&self.directory.join(&selected.file), ceiling, &self.cancel)?;
        self.admit_source(selected, identity, &bytes, ceiling)
    }

    fn admit_source(
        &mut self,
        selected: &wire::SourceFile,
        identity: crate::formal_source::SourceIdentities,
        bytes: &[u8],
        byte_limit: usize,
    ) -> Result<FormalSource> {
        let source = Source::read_typed(identity.native, &selected.file, bytes, byte_limit)
            .map_err(|refusal| {
                RunCause::Source(Box::new(SourceFailure {
                    native: fsl_foundation::diagnostic::source_refusal(&refusal, bytes, byte_limit),
                    diagnostic: fsl_cst::diagnostic::source_refusal(*refusal, byte_limit),
                }))
            })?;
        self.sources.push(source.clone());
        Ok(FormalSource::new(source, identity.formal))
    }
}

/// FR-664: refuse a current-snapshot `parameters` member before reading the
/// program or model sources. The selected snapshot is cached for the normal
/// clause reader so it is still consumed once.
#[ix_trace_rs::string_edge]
fn reject_current_parameters_before_sources(
    intake: &mut Intake<'_>,
    clause: Option<&wire::ClauseRun>,
) -> Result<()> {
    let Some(selection) = clause
        .and_then(|clause| clause.selection.clause.as_ref())
        .filter(|selection| selection.parameters.is_some())
    else {
        return Ok(());
    };
    let Some(clause) = clause else {
        return Err(RunCause::AnalyzeFault);
    };
    let _observation_limits =
        fsl_replay::spine::ObservationLimitsWire::resolve(clause.observation_limits.as_ref())
            .map_err(|error| RunCause::ClauseRequest {
                member: error.at,
                reason: error.reason,
            })?;
    let file = clause
        .observations
        .get(&selection.observation)
        .ok_or_else(|| RunCause::ClauseRequest {
            member: selection.observation.clone(),
            reason: "observation key is not present".to_owned(),
        })?;
    let bytes = intake.file(file, intake.remaining)?;
    let document: serde_json::Value = serde_json::from_slice(&bytes).map_err(RunCause::Json)?;
    if document["format"] == "filament.state.snapshot/v1" && document["observation"] == "current" {
        return Err(RunCause::ClauseRequest {
            member: "parameters".to_owned(),
            reason: "forbidden for current snapshot".to_owned(),
        });
    }
    intake.prefetched_observations.insert(file.clone(), bytes);
    Ok(())
}

/// The checked packages this thread has admitted for a run, for tests that
/// count the reads an items request makes.
#[cfg(feature = "test-support")]
pub fn package_admissions() -> usize {
    package_run::admission_count()
}

/// The request member an explicit export invocation requires.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportSelection {
    /// Generate target text from the request's `export` member.
    Ordinary,
    /// Admit the request's `export_evidence` member.
    Evidence,
}

pub use execution::{
    preflight_execution, preflight_execution_with_overrides, LinkedExecution, RunExecution,
};

/// One `native-run/1` job: the request file, what the caller supplies beside
/// it, and how its requirement items are settled (FR-961).
///
/// Which entry reads which member:
///
/// | Entry | Members read |
/// | --- | --- |
/// | [`run`] with `export` unset | every member except `export` |
/// | [`run`] with `export` set | `path`, `limits`, `overrides`, `export`, `execution` |
/// | [`prepare_run`] | `path`, `limits`, `overrides` |
///
/// A member an entry does not read is ignored, not refused.
pub struct RunRequest<'a> {
    /// The request file. Relative dependent paths use its parent. Read by
    /// every entry.
    pub path: &'a Path,
    /// The request and dependent-file byte ceilings. Read by every entry.
    pub limits: RunLimits,
    /// Request members supplied beside the request file (FR-640). Read by
    /// every entry.
    pub overrides: RequestOverrides<'a>,
    /// Negotiates each requirement item before a provider is called. Read by a
    /// run only; [`prepare_run`] and an export require it and never consult it.
    pub negotiate: &'a mut dyn Negotiate,
    /// Providers registered beside the starting registry. Read by a run only.
    pub providers: Vec<fsl_analyze::analyze::Engine>,
    /// The starting registry and the limits every provider request carries.
    /// Read by a run only.
    pub options: ProviderOptions,
    /// Cancels intake, preparation, execution, settlement and publication.
    /// When absent, the route creates its own handle for the finite deadline.
    pub cancel: Option<&'a filament_exact::Cancel>,
    /// The sole backend selection for [`run`]. Use [`preflight_execution`]
    /// before provider setup or [`RunExecution::supplied`] for an explicit
    /// implementation. Omission selects the interpreter. Exports and other
    /// interpreter-only routes refuse a different selection.
    pub execution: Option<RunExecution<'a>>,
    /// Require this export selection and execute the export in place of the
    /// run. Read by [`run`] only; [`prepare_run`] ignores it.
    pub export: Option<ExportSelection>,
    /// Stop the function call before this evaluator dispatch, the local
    /// `--stop-at-step N` diagnostic (FR-277-AC-17). Read by a function-call
    /// run without `requirements` only; every other route ignores it. The
    /// stop is an incomplete outcome; its build-specific step count is
    /// diagnostic and never a portable comparison.
    pub stop_at_step: Option<filament_eval::StopAtStep>,
    /// A test-only fault applied to a plan search's certificate or reported
    /// plan. The request and its wire format are unchanged. Read by a run only.
    #[cfg(feature = "test-support")]
    pub plan_fault: Option<&'a fsl_analyze::plan_search::PlanFault>,
}

impl<'a> RunRequest<'a> {
    /// The run of the request at `path` with the default byte ceilings and
    /// provider options, no override or provider, and no cancel handle.
    pub fn new(path: &'a Path, negotiate: &'a mut dyn Negotiate) -> Self {
        Self {
            path,
            limits: RunLimits::default(),
            overrides: RequestOverrides::default(),
            negotiate,
            providers: Vec::new(),
            options: ProviderOptions::default(),
            cancel: None,
            execution: None,
            export: None,
            stop_at_step: None,
            #[cfg(feature = "test-support")]
            plan_fault: None,
        }
    }
}

/// Read a native-run/1 job and execute it locally with fresh, bounded stage
/// state, the one run entry (FR-961). A call carrying `requirements` (FR-960)
/// settles its items against the starting registry selected by
/// `options.engine_set` (FR-964) with `providers` registered beside it; the
/// default starts with `Engines::fsl()`. Each item is negotiated by
/// `negotiate` before a provider is called, and every provider request carries
/// `options`' limits. The call's own evaluation is the same with and without
/// `requirements`, `providers` and `options`.
///
/// Function calls use FR-181's canonical argument and completed-value forms.
/// Verification plans and independent selections run through their existing
/// coordinators, preserving their dispositions and aggregate exit category.
/// Drivers dispatch the run verb here rather than through function-only
/// preparation and execution.
///
/// With `export`, the authored export request is read exactly once under the
/// byte ceilings and its explicit selection required. Raw duplicate names and
/// a non-closed envelope refuse before selection or dependent file reads.
/// Every admitted selection returns a lifecycle outcome. Evidence settlement
/// remains an unsupported capability.
///
/// # Errors
///
/// The located command refusal; `invalid-request` naming `providers` when a
/// provider repeats a registered `BackendId`, before any stage runs.
#[implements("FR-296-AC-4", "FR-296-AC-8", "FR-296-AC-9")]
#[implements("FR-287-AC-15")]
pub fn run(request: &mut RunRequest<'_>) -> std::result::Result<RunResult, Box<RunError>> {
    run_with_caller_deadline(request, false, None)
}

/// Execute the ordinary Run route and passively observe supported phase boundaries.
///
/// The observer must leave execution controls unchanged. Only boundaries
/// reached by the request and exposed by their owners emit observations.
///
/// # Errors
/// Returns the same errors as [`run`].
pub fn run_observing_phases(
    request: &mut RunRequest<'_>,
    phases: AnalyzePhaseObserver<'_>,
) -> std::result::Result<RunResult, Box<RunError>> {
    run_with_caller_deadline(request, false, Some(phases))
}

/// A controlled clock for route checkpoint tests. The supplied clock belongs
/// to this invocation, including any independently bounded monitor records.
#[cfg(feature = "test-support")]
pub use analyze::deadline::DeadlineCheckpoint;

#[cfg(feature = "test-support")]
/// Execute one run with an explicitly supplied monotonic test clock.
pub fn run_with_test_clock(
    request: &mut RunRequest<'_>,
    now: std::sync::Arc<dyn Fn(DeadlineCheckpoint) -> std::time::Duration + Send + Sync>,
) -> std::result::Result<RunResult, Box<RunError>> {
    let cancel = request.cancel.cloned().unwrap_or_default();
    let deadline = analyze::deadline::RouteDeadline::start_with_fake_now(
        &cancel,
        std::time::Duration::from_millis(
            request.limits.deadline_ms(request.overrides.deadline_ms()),
        ),
        now,
    );
    deadline.run(|deadline| run_with_deadline(request, &cancel, deadline, false, None))
}

/// Whether a verification plan already settles a step as cancelled. Its
/// category may be that of a more severe sibling (FR-285), so the exit code
/// alone does not tell.
fn plan_reports_cancel(result: &RunResult) -> bool {
    result.value.as_value()["verification_plan"]["dispositions"]
        .as_object()
        .is_some_and(|steps| {
            steps
                .values()
                .any(|step| step["result"]["code"] == "cancelled")
        })
}

/// Resolve an in-memory result at its publication boundary. A result which
/// already reports an observed cancellation keeps the original stop evidence.
fn publish_run_result(
    result: Result<RunResult>,
    deadline: &analyze::deadline::RouteDeadline<'_>,
) -> Result<RunResult> {
    let result = result?;
    let before = deadline.cancel().cause();
    match deadline.commit_at(analyze::deadline::DeadlineCheckpoint::RunPublication) {
        Some(cause)
            if before.is_none() || (result.exit_code != 22 && !plan_reports_cancel(&result)) =>
        {
            output::cancelled_run_publication(result, cause)
        }
        _ => Ok(result),
    }
}

/// Run a specifically trusted local source evaluation without its default
/// execution deadline. Its bounded intake is still checked and an authored
/// finite deadline still applies. Replay, checked packages, independent
/// checks, and provider-routed requests cannot opt out through this entry.
pub fn run_trusted_local(
    request: &mut RunRequest<'_>,
    deadline: fsl_analyze::analyze::DeadlineSupply,
) -> std::result::Result<RunResult, Box<RunError>> {
    match deadline {
        fsl_analyze::analyze::DeadlineSupply::Unbounded => {
            run_with_caller_deadline(request, true, None)
        }
        fsl_analyze::analyze::DeadlineSupply::Milliseconds(milliseconds) => {
            run_with_inherited_deadline(
                request,
                milliseconds.min(request.limits.deadline_ms(request.overrides.deadline_ms())),
                false,
                None,
            )
        }
    }
}

fn run_with_caller_deadline(
    request: &mut RunRequest<'_>,
    trusted_unbounded: bool,
    phases: Option<AnalyzePhaseObserver<'_>>,
) -> std::result::Result<RunResult, Box<RunError>> {
    let trusted_unbounded = trusted_unbounded
        && request.limits.deadline_ms.is_none()
        && request.overrides.limits.is_none_or(|limits| {
            !limits.contains_key(&fsl_foundation::Setting::EvaluationDeadlineMs)
        });
    run_with_inherited_deadline(
        request,
        request.limits.deadline_ms(request.overrides.deadline_ms()),
        trusted_unbounded,
        phases,
    )
}

fn run_with_inherited_deadline(
    request: &mut RunRequest<'_>,
    milliseconds: u64,
    trusted_unbounded: bool,
    phases: Option<AnalyzePhaseObserver<'_>>,
) -> std::result::Result<RunResult, Box<RunError>> {
    if let Some(deadline) = request.execution.and_then(|execution| execution.deadline) {
        let cancel = deadline.cancel();
        if request.cancel.is_some_and(|provided| provided != cancel) {
            return Err(RunError::unlocated(
                fsl_replay::Operation::Execute,
                RunCause::ClauseRequest {
                    member: "cancel".to_owned(),
                    reason: "the run must inherit the preflight cancellation handle".to_owned(),
                },
            ));
        }
        return deadline.run(|deadline| {
            deadline.shorten(Some(milliseconds));
            run_with_deadline(request, cancel, deadline, trusted_unbounded, phases)
        });
    }
    let cancel = request.cancel.cloned().unwrap_or_default();
    analyze::deadline::with_route_deadline(
        &cancel,
        std::time::Duration::from_millis(milliseconds),
        |deadline| run_with_deadline(request, &cancel, deadline, trusted_unbounded, phases),
    )
}

fn trusted_local_source(bytes: &[u8]) -> Result<Option<u64>> {
    let refused = || {
        RunCause::ClauseRequest {
        member: "deadline_ms".to_owned(),
        reason: "only an explicitly trusted local source call or clause can disable its default deadline".to_owned(),
    }
    };
    let Object(envelope): Object<wire::Envelope<'_>> = serde_json::from_slice(bytes)?;
    if envelope.format != WireFormat::RunRequest.as_str() {
        return Err(refused());
    }
    let request: wire::Request = request(bytes)?;
    if request.program.is_none()
        || request.package.is_some()
        || request.requirements.is_some()
        || request.require_certified.is_some()
        || request
            .call
            .as_ref()
            .is_some_and(|call| call.requirements.is_some())
        || !matches!(
            selected_route(&request),
            Some(overrides::RunRoute::Call | overrides::RunRoute::Clause)
        )
    {
        return Err(refused());
    }
    Ok(request.deadline_ms)
}

#[implements("FR-296-AC-8", "FR-296-AC-9", "FR-961-AC-5")]
fn run_with_deadline(
    request: &mut RunRequest<'_>,
    cancel: &filament_exact::Cancel,
    deadline: &analyze::deadline::RouteDeadline<'_>,
    trusted_unbounded: bool,
    phases: Option<AnalyzePhaseObserver<'_>>,
) -> std::result::Result<RunResult, Box<RunError>> {
    let path = request.path;
    let limits = request.limits;
    let overrides = &request.overrides;
    let negotiate = &mut *request.negotiate;
    let providers = &request.providers;
    let options = &request.options;
    let execution = request.execution;
    let export = request.export;
    let stop_at = request.stop_at_step;
    #[cfg(feature = "test-support")]
    let plan_fault = request.plan_fault;
    let entry = if export.is_some() {
        fsl_replay::Operation::Export
    } else {
        fsl_replay::Operation::Execute
    };
    let unlocated = |cause| RunError::unlocated(entry, cause);
    deadline.poll();
    let stopped = cancel
        .cause()
        .filter(|cause| *cause == filament_exact::CancelCause::Requested && export.is_none());
    if stopped.is_none() {
        poll_input_cancel(cancel, path).map_err(unlocated)?;
    }
    if trusted_unbounded && export.is_some() {
        return Err(unlocated(RunCause::ClauseRequest {
            member: "deadline_ms".to_owned(),
            reason: "export requires a finite deadline".to_owned(),
        }));
    }
    if let Some(selected) = execution {
        selected.check_supply().map_err(unlocated)?;
    }
    if let Some(selection) = export {
        require_interpreter(execution.map(|selected| selected.backend)).map_err(unlocated)?;
        let action = |directory: &Path, bytes: &[u8]| {
            deadline.shorten(analyze::deadline::request_milliseconds(bytes)?);
            poll_input_cancel(cancel, path)?;
            export::run_selected_bytes(
                directory, bytes, selection, limits, overrides, cancel, deadline,
            )
        };
        if let Some(bytes) =
            execution::retained_input(execution, path, limits.request_bytes, entry)?
        {
            return export::check_selected(bytes, selection)
                .and_then(|()| runtime_sources::validate_bytes(bytes))
                .and_then(|()| action(path.parent().unwrap_or(Path::new(".")), bytes))
                .map_err(unlocated);
        }
        return with_checked_request(
            entry,
            path,
            limits.request_bytes,
            cancel,
            |bytes| export::check_selected(bytes, selection),
            action,
        );
    }
    // FR-961-AC-5 admits the requested call's items under a separate handle,
    // within the original deadline. Classification and admission share input.
    let admission = filament_exact::Cancel::new();
    let child = stopped.map(|_| deadline.for_required_call_admission(&admission));
    let deadline = child.as_ref().unwrap_or(deadline);
    let retained = execution::retained_input(execution, path, limits.request_bytes, entry)?;
    let result = (|| {
        let owned;
        let input = if let Some(cause) = stopped {
            poll_input_cancel(deadline.cancel(), path).map_err(unlocated)?;
            let bytes = if let Some(bytes) = retained {
                bytes
            } else {
                // Until a bounded request identifies a required call, the
                // original stop still owns the outcome.
                owned = read_stopped_request(path, limits.request_bytes, deadline.cancel())
                    .ok()
                    .flatten();
                owned
                    .as_deref()
                    .ok_or_else(|| unlocated(input_cancelled(cause, path)))?
            };
            if !request_shape::requires_call_items(bytes) {
                return Err(unlocated(input_cancelled(cause, path)));
            }
            Some(bytes)
        } else {
            retained
        };
        run_configured(
            path,
            limits,
            overrides,
            input,
            Settlement {
                negotiate,
                providers: providers.clone(),
                options,
                cancel: deadline.cancel(),
                execution,
                deadline,
                trusted_unbounded,
                stop_at,
                stopped,
                phases,
                #[cfg(feature = "test-support")]
                plan_fault,
            },
        )
    })();
    if let Some(first) = stopped {
        result.map_err(|mut error| {
            error.cause.retain_required_call_stop(first);
            error
        })
    } else {
        result
    }
}

/// How a run settles its call's requirement items (FR-961).
struct Settlement<'a> {
    negotiate: &'a mut dyn Negotiate,
    providers: Vec<fsl_analyze::analyze::Engine>,
    options: &'a ProviderOptions,
    cancel: &'a filament_exact::Cancel,
    execution: Option<RunExecution<'a>>,
    deadline: &'a analyze::deadline::RouteDeadline<'a>,
    trusted_unbounded: bool,
    stop_at: Option<filament_eval::StopAtStep>,
    stopped: Option<filament_exact::CancelCause>,
    phases: Option<AnalyzePhaseObserver<'a>>,
    #[cfg(feature = "test-support")]
    plan_fault: Option<&'a fsl_analyze::plan_search::PlanFault>,
}

#[implements("FR-961-AC-7")]
#[implements("FR-755-AC-2", "FR-755-AC-4")]
#[implements("FR-296-AC-5", "FR-296-AC-7", "FR-296-AC-8")]
#[implements("FR-287-AC-15")]
fn run_configured(
    path: &Path,
    limits: RunLimits,
    overrides: &RequestOverrides<'_>,
    input: Option<&[u8]>,
    settlement: Settlement<'_>,
) -> std::result::Result<RunResult, Box<RunError>> {
    let Settlement {
        negotiate,
        providers,
        options,
        cancel,
        execution,
        deadline,
        trusted_unbounded,
        stop_at,
        stopped,
        phases,
        #[cfg(feature = "test-support")]
        plan_fault,
    } = settlement;
    let execution_backend = execution.map(|selected| selected.backend);
    let compiled =
        execution_backend.filter(|kind| *kind != fsl_replay::ExecutionBackendChoice::Interpreter);
    // FR-644: a `native-monitor/1` request runs its record file as the batch
    // stream. FR-961 admits the request envelope before building the provider
    // registry, then fixes the registry before any stage runs.
    // FR-865: the sources an items request admitted locate its refusal.
    let mut item_sources = crate::Sources::default();
    let maximum = limits.request_bytes;
    let intake = AnalyzePhase::Intake.begin(phases);
    execution::with_input(
        execution,
        path,
        maximum,
        cancel,
        input,
        |directory, bytes, operation| {
            drop(intake);
            let requested = if trusted_unbounded {
                trusted_local_source(bytes)?
            } else {
                analyze::deadline::request_milliseconds(bytes)?
            };
            deadline.shorten(requested);
            if stopped.is_some() {
                deadline.poll_at(analyze::deadline::DeadlineCheckpoint::RunRequiredCallAdmission);
            }
            poll_input_cancel(cancel, path)?;
            if trusted_unbounded && requested.is_none() {
                deadline.finish_window();
            }
            let engines = analyze::engines_with(providers, options)?;
            let settle = Settle {
                negotiator: std::cell::RefCell::new(&mut *negotiate),
                engines: &engines,
                cancel,
                deadline: Some(deadline),
                ledger: &fsl_analyze::analyze::document::SettledLedger::default(),
                stopped,
            };
            if let Some(backend) = compiled {
                let preparation = AnalyzePhase::Preparation.begin(phases);
                let prepared = prepare_run_bytes_with_sources(
                    directory,
                    bytes,
                    limits.dependent_bytes,
                    overrides,
                    &mut item_sources,
                    None,
                    backend,
                    cancel,
                )?;
                drop(preparation);
                item_sources = prepared.admitted_sources();
                return publish_run_result(
                    execute_prepared(prepared, &settle, execution, stop_at, phases),
                    deadline,
                );
            }
            if monitor::is_monitor_request(bytes) {
                monitor::run_bytes(
                    directory,
                    bytes,
                    limits.dependent_bytes,
                    overrides,
                    &settle,
                    deadline,
                )
            } else if replay::is_replay_request(bytes) {
                // FR-862: a `native-replay/1` request replays its FR-336 request.
                let caller = overrides::command_limits(
                    overrides::RunRoute::Replay,
                    CommandLimits::replay(),
                    overrides,
                )?;
                replay::run_bytes(
                    directory,
                    path.to_str(),
                    bytes,
                    limits.dependent_bytes,
                    &caller,
                    cancel,
                    deadline,
                )
            } else {
                // FR-1045 closes the relationship selection. Check duplicate
                // names before special request readers (notably export's unique
                // JSON admission) normalize the raw request and lose the later
                // member's JSON Pointer.
                if let Some(member) =
                    relationships::duplicate_selection_member(bytes).map_err(RunCause::Json)?
                {
                    return Err(RunCause::ClauseRequest {
                        member,
                        reason: "member is repeated".to_owned(),
                    });
                }
                if let Some(result) =
                    export::run_bytes(directory, bytes, limits, overrides, cancel, deadline)?
                {
                    return Ok(result);
                }
                plan::check_member(bytes)?;
                if let Some(result) = plan::run_bytes(directory, bytes, limits, overrides, &settle)?
                {
                    return publish_run_result(Ok(result), deadline);
                }
                if let Some(result) = check_argv(directory, bytes, overrides, operation, cancel)? {
                    publish_run_result(Ok(result), deadline)
                } else if let Some(result) = synthesis::run_bytes(
                    directory,
                    bytes,
                    limits,
                    overrides,
                    &settle,
                    deadline,
                    #[cfg(feature = "test-support")]
                    plan_fault,
                )? {
                    publish_run_result(Ok(result), deadline)
                } else if let Some(result) = items::run_bytes(
                    directory,
                    bytes,
                    limits,
                    overrides,
                    &settle,
                    execution_backend,
                    &mut item_sources,
                )? {
                    Ok(result)
                } else {
                    #[cfg(feature = "filament-extraction")]
                    if let Some(result) = run_extracted_clause_bytes(
                        directory,
                        bytes,
                        limits.dependent_bytes,
                        overrides,
                        execution_backend,
                        cancel,
                    )? {
                        return publish_run_result(Ok(result), deadline);
                    }
                    let preparation = AnalyzePhase::Preparation.begin(phases);
                    let prepared = prepare_run_bytes_with_sources(
                        directory,
                        bytes,
                        limits.dependent_bytes,
                        overrides,
                        &mut item_sources,
                        None,
                        fsl_replay::ExecutionBackendChoice::Interpreter,
                        cancel,
                    )?;
                    drop(preparation);
                    *operation = prepared.operation();
                    item_sources = prepared.admitted_sources();
                    publish_run_result(
                        execute_prepared(prepared, &settle, execution, stop_at, phases),
                        deadline,
                    )
                }
            }
        },
    )
    .map_err(|mut error| {
        if !item_sources.is_empty() {
            error.sources = item_sources;
        }
        error
    })
}

#[cfg(feature = "filament-extraction")]
#[implements("FR-296-AC-5")]
fn run_extracted_clause_bytes(
    directory: &Path,
    bytes: &[u8],
    dependent_bytes: usize,
    overrides: &RequestOverrides<'_>,
    execution_backend: Option<fsl_replay::ExecutionBackendChoice>,
    cancel: &filament_exact::Cancel,
) -> Result<Option<RunResult>> {
    // Only an extraction request is read as a tree: any other document may
    // nest deeper than a tree reader admits (FR-650).
    if !wire::RequestMembers::read(bytes)
        .map_err(RunCause::Json)?
        .is_some_and(|document| document.selects_extraction())
    {
        return Ok(None);
    }
    let value: serde_json::Value = serde_json::from_slice(bytes).map_err(RunCause::Json)?;
    let request =
        read_clause_run_request_bytes(directory, bytes, Some(dependent_bytes), overrides, cancel)?;
    let accounting = request.accounting;
    require_interpreter(execution_backend)?;
    let extraction = match &request.source {
        fsl_replay::spine::ClauseRunSource::Extracted(_) => {
            Some(extraction_record(&request.source, &value)?)
        }
        _ => None,
    };
    let mut output_owner = package_run::output_owner();
    let (report, selection) = fsl_replay_clause::spine::clause::run_clause_retaining_selection(
        request, cancel,
    )
    .map_err(|error| RunCause::ClauseRequest {
        member: "clause".to_owned(),
        reason: error.to_string(),
    })?;
    let Some((extraction, map)) = extraction else {
        return output::clause_report(report, &selection, &mut output_owner, accounting, cancel)
            .map(Some);
    };
    output::clause_report_with_extraction(
        report,
        &selection,
        extraction,
        &map,
        &mut output_owner,
        accounting,
        cancel,
    )
    .map(Some)
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ExtensionSetFile {
    format: String,
    #[serde(deserialize_with = "wire::extensions")]
    extensions: Vec<wire::Extension>,
}

/// FR-562: route the in-process `check --extensions` command surface to the
/// source-only check API used by FSL's integration harness.
#[ix_trace_rs::string_edge]
#[implements(
    "FR-355-AC-1",
    "FR-355-AC-2",
    "FR-355-AC-3",
    "FR-355-AC-4",
    "FR-355-AC-5",
    "FR-355-AC-6",
    "FR-355-AC-7",
    "FR-355-AC-8",
    "FR-355-AC-9"
)]
#[implements("FR-255-AC-59")]
#[implements("FR-287-AC-15")]
fn check_argv(
    directory: &Path,
    bytes: &[u8],
    overrides: &RequestOverrides<'_>,
    operation: &mut fsl_replay::Operation,
    cancel: &filament_exact::Cancel,
) -> Result<Option<RunResult>> {
    let value: serde_json::Value = match serde_json::from_slice(bytes) {
        Ok(value) => value,
        Err(_) => return Ok(None),
    };
    let Some(arguments) = value.get("argv") else {
        return Ok(None);
    };
    let arguments = arguments
        .as_array()
        .ok_or_else(|| RunCause::ClauseRequest {
            member: "argv".to_owned(),
            reason: "expected an array of strings".to_owned(),
        })?
        .iter()
        .map(|argument| {
            argument.as_str().ok_or_else(|| RunCause::ClauseRequest {
                member: "argv".to_owned(),
                reason: "expected an array of strings".to_owned(),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    if arguments.first().copied() != Some("check") {
        return Ok(None);
    }
    // Argument documents bypass envelope admission. This is the first
    // point at which the command knows the selected verb.
    *operation = fsl_replay::Operation::Check;
    overrides::admit(overrides::RunRoute::CheckArgv, overrides)?;
    poll_cancel(cancel)?;
    let mut markdown = false;
    let mut fences = false;
    let mut format = None;
    let mut extensions_file = None;
    let mut inventory_root = None;
    let mut fence_alias = None;
    let mut fence_output = None;
    let mut module_roots = Vec::new();
    let mut positionals = Vec::new();
    let mut index = 1;
    let mut options_enabled = true;
    while let Some(argument) = arguments.get(index).copied() {
        if options_enabled && argument == "--" {
            options_enabled = false;
            index += 1;
            continue;
        }
        if !options_enabled {
            positionals.push(argument);
            index += 1;
            continue;
        }
        match argument {
            "--markdown" => {
                if markdown {
                    return Err(check_option_refusal(
                        "--markdown",
                        "is given more than once",
                    ));
                }
                markdown = true;
                index += 1;
            }
            "--fences" => {
                if fences {
                    return Err(check_option_refusal("--fences", "is given more than once"));
                }
                fences = true;
                index += 1;
            }
            option @ ("--root" | "--alias" | "--module-root" | "--output") => {
                let slot = match option {
                    "--root" => &mut inventory_root,
                    "--alias" => &mut fence_alias,
                    "--output" => &mut fence_output,
                    _ => {
                        module_roots.push(
                            arguments
                                .get(index + 1)
                                .copied()
                                .ok_or_else(|| check_option_refusal(option, "expects a value"))?,
                        );
                        index += 2;
                        continue;
                    }
                };
                if slot.is_some() {
                    return Err(check_option_refusal(option, "is given more than once"));
                }
                match arguments.get(index + 1) {
                    Some(value) if !value.starts_with("--") => *slot = Some(*value),
                    _ => return Err(check_option_refusal(option, "expects a value")),
                }
                index += 2;
            }
            option @ ("--format" | "--extensions") => {
                let slot = if option == "--format" {
                    &mut format
                } else {
                    &mut extensions_file
                };
                if slot.is_some() {
                    return Err(check_option_refusal(option, "is given more than once"));
                }
                match arguments.get(index + 1) {
                    Some(value) if !value.starts_with("--") => *slot = Some(*value),
                    _ => return Err(check_option_refusal(option, "expects a value")),
                }
                index += 2;
            }
            argument if argument.starts_with("--") => {
                return Err(check_option_refusal(argument, "is not recognized"));
            }
            argument => {
                positionals.push(argument);
                index += 1;
            }
        }
    }
    if format.is_some_and(|format| format != "json") {
        return Err(RunCause::ClauseRequest {
            member: "format".to_owned(),
            reason: "check supports only json".to_owned(),
        });
    }
    if fences {
        let both = markdown || extensions_file.is_some();
        let (false, Some(root), Some(alias)) = (both, inventory_root, fence_alias) else {
            return Err(check_option_refusal(
                "--fences",
                "requires --root and --alias and cannot be combined with --markdown or --extensions",
            ));
        };
        return fence_check(
            directory,
            root,
            alias,
            &module_roots,
            &positionals,
            fence_output,
            cancel,
        )
        .map(|mut result| {
            // Keep the argument document on the native-run wire result path.
            result.outcome = None;
            Some(result)
        });
    }
    if inventory_root.is_some()
        || fence_alias.is_some()
        || fence_output.is_some()
        || !module_roots.is_empty()
    {
        return Err(check_option_refusal(
            "--root/--alias/--module-root/--output",
            "are valid only with --fences",
        ));
    }
    let (identity, source) = match positionals.as_slice() {
        [source] if !markdown => (None, *source),
        [authority, name, source] => (Some((*authority, *name)), *source),
        _ => return Err(check_argv_refusal()),
    };
    let extensions = match extensions_file {
        Some(set_path) => {
            let set_bytes = read_file_with_cancel(&directory.join(set_path), TOTAL_BYTES, cancel)?;
            let set: ExtensionSetFile = serde_json::from_slice(&set_bytes)?;
            if set.format != "filament.extension-set/v1" {
                return Err(RunCause::ClauseRequest {
                    member: "format".to_owned(),
                    reason: "expected filament.extension-set/v1".to_owned(),
                });
            }
            set.extensions
                .into_iter()
                .map(|extension| CheckExtensionInput {
                    authority: extension.authority,
                    identity: extension.identity,
                    file: directory.join(extension.file),
                    depends_on: extension
                        .depends_on
                        .into_iter()
                        .map(|dependency| (dependency.authority, dependency.identity))
                        .collect(),
                    capabilities: extension.capabilities,
                })
                .collect()
        }
        None => Vec::new(),
    };
    if markdown {
        let (authority, name) = identity.ok_or_else(check_argv_refusal)?;
        return check_markdown_argv(directory, authority, name, source, extensions).map(Some);
    }
    let source_path = Path::new(source);
    let source_path = if source_path.is_absolute() {
        source_path.to_path_buf()
    } else {
        directory.join(source_path)
    };
    let outcome = check_outcome_under_deadline(
        &source_path,
        &CheckInputs {
            extensions,
            ..CheckInputs::default()
        },
        None,
        &std::collections::BTreeMap::new(),
        cancel,
    );
    let exit_code = outcome.document().category().exit_code();
    let document = crate::outcome_format::outcome_document_value(outcome.document())
        .map_err(RunCause::Output)?;
    Ok(Some(RunResult {
        exit_code,
        value: NativeResult::check_document(document),
        outcome: None,
        requirements: None,
        sources: crate::Sources::default(),
    }))
}

fn require_fence_inventory(module_roots: &[&str], artifact_paths: &[&str]) -> Result<()> {
    if artifact_paths.is_empty() || module_roots.is_empty() {
        return Err(check_option_refusal(
            "--fences",
            "requires at least one artifact path and one --module-root",
        ));
    }
    Ok(())
}

/// One artifact of a bundle inventory, read from under the bundle root.
#[cfg(feature = "filament-extraction")]
struct LoadedArtifact {
    path: String,
    bytes: Vec<u8>,
}

/// Resolve the bundle root against `directory` and read each named artifact
/// from under it; an artifact path may not leave the root.
#[cfg(feature = "filament-extraction")]
fn load_fence_artifacts(
    directory: &Path,
    root: &str,
    artifact_paths: &[&str],
    cancel: &filament_exact::Cancel,
) -> Result<(PathBuf, Vec<LoadedArtifact>)> {
    let root = Path::new(root);
    let root = if root.is_absolute() {
        root.to_path_buf()
    } else {
        directory.join(root)
    };
    let mut loaded = Vec::with_capacity(artifact_paths.len());
    for path in artifact_paths {
        let relative = Path::new(path);
        if relative.is_absolute()
            || relative
                .components()
                .any(|part| part == std::path::Component::ParentDir)
        {
            return Err(RunCause::ClauseRequest {
                member: "artifacts".to_owned(),
                reason: format!("artifact path {path:?} must stay under --root"),
            });
        }
        let bytes = read_file_with_cancel(&root.join(relative), TOTAL_BYTES, cancel)?;
        loaded.push(LoadedArtifact {
            path: relative.to_string_lossy().into_owned(),
            bytes,
        });
    }
    Ok((root, loaded))
}

/// The Quire module roots, resolved against `directory`.
#[cfg(feature = "filament-extraction")]
fn resolve_module_roots(directory: &Path, module_roots: &[&str]) -> Vec<PathBuf> {
    module_roots
        .iter()
        .map(|path| {
            let path = Path::new(path);
            if path.is_absolute() {
                path.to_path_buf()
            } else {
                directory.join(path)
            }
        })
        .collect()
}

/// Check the named artifacts' Filament fences and retain the typed outcome.
///
/// Resolve relative roots against `directory` and artifact paths against `root`.
/// The wire report and exit code match the `check --fences` route.
#[cfg(feature = "filament-extraction")]
#[implements(
    "FR-355-AC-1",
    "FR-355-AC-2",
    "FR-355-AC-3",
    "FR-355-AC-4",
    "FR-355-AC-5",
    "FR-355-AC-6",
    "FR-355-AC-7",
    "FR-355-AC-8",
    "FR-355-AC-9",
    "FR-355-AC-11",
    "FR-355-AC-12"
)]
pub fn check_fences(
    directory: &Path,
    root: &str,
    alias: &str,
    module_roots: &[&str],
    artifact_paths: &[&str],
) -> std::result::Result<RunResult, RunCause> {
    fence_check(
        directory,
        root,
        alias,
        module_roots,
        artifact_paths,
        None,
        &filament_exact::Cancel::new(),
    )
}

/// [`check_fences`] under the run's cancellation handle, which carries its
/// deadline.
#[cfg(feature = "filament-extraction")]
fn fence_check(
    directory: &Path,
    root: &str,
    alias: &str,
    module_roots: &[&str],
    artifact_paths: &[&str],
    output: Option<&str>,
    cancel: &filament_exact::Cancel,
) -> std::result::Result<RunResult, RunCause> {
    require_fence_inventory(module_roots, artifact_paths)?;
    let (root, loaded) = load_fence_artifacts(directory, root, artifact_paths, cancel)?;
    let module_roots = resolve_module_roots(directory, module_roots);
    let intake_artifacts: Vec<_> = loaded
        .iter()
        .map(|artifact| fsl_model_intake::ArtifactInput {
            path: &artifact.path,
            bytes: &artifact.bytes,
        })
        .collect();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        cancel,
    );
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let admitted = fsl_model_intake::package_input_from_inventory(
        &root,
        &intake_artifacts,
        &module_roots,
        fsl_replay::spine::CheckLimits::default()
            .spine
            .model
            .intake
            .input_bytes,
        cancel,
        ctx.bounds(),
        ctx.builder(),
    );
    let admitted = match admitted {
        Ok(admitted) => admitted,
        Err(failure) => {
            let stopped = match failure {
                fsl_model_intake::InventoryPackageFailure::InputLimit(limit) => {
                    fsl_foundation::diagnostic::StageFailure::Limit(limit)
                }
                fsl_model_intake::InventoryPackageFailure::Cancelled(cause) => {
                    fsl_foundation::diagnostic::StageFailure::Cancelled(cause)
                }
                fsl_model_intake::InventoryPackageFailure::Stopped(stop) => {
                    return Err(ctx_stop(&ctx, stop));
                }
                failure @ fsl_model_intake::InventoryPackageFailure::FcdLimit { .. } => {
                    fsl_foundation::diagnostic::StageFailure::Refused(
                        fsl_replay::spine::FilamentFenceCheckCause::Intake {
                            code: fsl_foundation::Code::ResourceExhausted,
                            detail: failure.to_string(),
                        },
                    )
                }
                failure => fsl_foundation::diagnostic::StageFailure::Refused(
                    fsl_replay::spine::FilamentFenceCheckCause::Intake {
                        code: fsl_foundation::Code::InvalidModelBinding,
                        detail: failure.to_string(),
                    },
                ),
            };
            let outcome = fsl_replay::OutcomeDocument::from_filament_fence_failure(&stopped);
            let exit_code = outcome.category().exit_code();
            let document = crate::outcome_format::outcome_document_value(&outcome)
                .map_err(RunCause::Output)?;
            return Ok(RunResult {
                exit_code,
                value: NativeResult::check_document(document),
                outcome: Some(outcome),
                requirements: None,
                sources: crate::Sources::default(),
            });
        }
    };
    let metadata = admitted
        .artifacts
        .iter()
        .map(|(path, artifact)| {
            (
                path.clone(),
                fsl_replay::spine::FenceArtifactMetadata {
                    id: artifact.name.clone(),
                },
            )
        })
        .collect();
    let artifacts: Vec<_> = loaded
        .iter()
        .map(|artifact| {
            let document = admitted.artifacts.get(&artifact.path);
            let id = document.map_or("spec", |document| document.id.as_str());
            fsl_replay::spine::FenceArtifact {
                path: &artifact.path,
                bytes: &artifact.bytes,
                identity: fsl_foundation::SourceIdentity::new(
                    "file",
                    format!("ix://{}/{id}", admitted.identity),
                ),
            }
        })
        .collect();
    let request = fsl_replay::spine::FenceCheckRequest {
        inventory: &artifacts,
        package: &admitted.input,
        artifacts: &metadata,
        alias,
    };
    let outcome = match fsl_replay::spine::check_fences(
        &request,
        fsl_replay::spine::CheckLimits::default(),
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(report) => fsl_replay::OutcomeDocument::from_filament_fences(&report.into_value()),
        Err(failure) => fsl_replay::OutcomeDocument::from_filament_fence_failure(&failure),
    };
    let exit_code = outcome.category().exit_code();
    if let (0, Some(output)) = (exit_code, output) {
        write_fence_package(directory, output, &admitted, ctx.bounds().cancel())?;
    }
    let document =
        crate::outcome_format::outcome_document_value(&outcome).map_err(RunCause::Output)?;
    Ok(RunResult {
        exit_code,
        value: NativeResult::check_document(document),
        outcome: Some(outcome),
        requirements: None,
        sources: crate::Sources::default(),
    })
}

/// The format of the package file `check --fences --output` writes.
#[cfg(feature = "filament-extraction")]
const FENCE_PACKAGE_FORMAT: &str = "fsl.fence-package/1";

/// The checked package a bundle lowers to, with each record's id by artifact
/// path, so a later `fsl run` reads it instead of lowering the bundle again.
#[cfg(feature = "filament-extraction")]
fn write_fence_package(
    directory: &Path,
    output: &str,
    admitted: &fsl_model_intake::InventoryPackage,
    cancel: &filament_exact::Cancel,
) -> Result<()> {
    let documents: Vec<&serde_json::Value> = admitted
        .input
        .iter()
        .map(|(_, document)| document.tree())
        .collect();
    let artifacts: std::collections::BTreeMap<&str, &str> = admitted
        .artifacts
        .iter()
        .map(|(path, artifact)| (path.as_str(), artifact.name.as_str()))
        .collect();
    let body = serde_json::json!({
        "format": FENCE_PACKAGE_FORMAT,
        "identity": admitted.identity.to_string(),
        "artifacts": artifacts,
        "documents": documents,
    });
    // Staged and published without replacing: the name may be a source file.
    output_file::write_new_file_cancellable(
        &directory.join(output),
        &serde_json::to_vec(&body)?,
        cancel,
        &|| {},
        &|| {},
    )
}

/// The package file `check --fences --output` wrote.
#[cfg(feature = "filament-extraction")]
#[derive(serde::Deserialize)]
struct FencePackageFile {
    format: String,
    identity: String,
    artifacts: std::collections::BTreeMap<String, String>,
    documents: Vec<serde_json::Value>,
}

#[cfg(not(feature = "filament-extraction"))]
fn fence_check(
    _directory: &Path,
    _root: &str,
    _alias: &str,
    module_roots: &[&str],
    artifact_paths: &[&str],
    _output: Option<&str>,
    _cancel: &filament_exact::Cancel,
) -> Result<RunResult> {
    require_fence_inventory(module_roots, artifact_paths)?;
    Err(RunCause::ClauseRequest {
        member: "--fences".to_owned(),
        reason: "this build has no Quire extraction (feature filament-extraction)".to_owned(),
    })
}

#[cfg(feature = "filament-extraction")]
fn check_markdown_argv(
    directory: &Path,
    authority: &str,
    name: &str,
    source: &str,
    extensions: Vec<CheckExtensionInput>,
) -> Result<RunResult> {
    let document = check_markdown_document(directory, authority, name, source, extensions)?;
    let exit_code = document.category().exit_code();
    let document =
        crate::outcome_format::outcome_document_value(&document).map_err(RunCause::Output)?;
    Ok(RunResult {
        exit_code,
        value: NativeResult::check_document(document),
        outcome: None,
        requirements: None,
        sources: crate::Sources::default(),
    })
}

#[cfg(not(feature = "filament-extraction"))]
fn check_markdown_argv(
    _directory: &Path,
    _authority: &str,
    _name: &str,
    _source: &str,
    _extensions: Vec<CheckExtensionInput>,
) -> Result<RunResult> {
    Err(RunCause::ClauseRequest {
        member: "--markdown".to_owned(),
        reason:
            "this build of fsl-command has no Markdown extraction (feature filament-extraction)"
                .to_owned(),
    })
}

fn check_option_refusal(option: &str, reason: &str) -> RunCause {
    RunCause::ClauseRequest {
        member: option.to_owned(),
        reason: format!("check option {option} {reason}"),
    }
}

fn check_argv_refusal() -> RunCause {
    RunCause::ClauseRequest {
        member: "argv".to_owned(),
        reason: "check expects [--markdown] [--extensions <file>] [--format json] a source, or --fences --root <path> --module-root <path> --alias <name> <artifact>..."
            .to_owned(),
    }
}

/// FR-662, FSpec FR-563: check every `ix:native` fence of one Markdown
/// document, naming each body `<identity>#<clause id>`.
#[cfg(feature = "filament-extraction")]
fn check_markdown_document(
    directory: &Path,
    authority: &str,
    name: &str,
    source: &str,
    extensions: Vec<CheckExtensionInput>,
) -> Result<fsl_replay::OutcomeDocument> {
    let wire_extensions = extensions
        .iter()
        .map(|extension| wire::Extension {
            authority: extension.authority.clone(),
            identity: extension.identity.clone(),
            file: extension
                .file
                .strip_prefix(directory)
                .unwrap_or(&extension.file)
                .to_string_lossy()
                .into_owned(),
            depends_on: extension
                .depends_on
                .iter()
                .map(|(authority, identity)| wire::DefinitionReference {
                    authority: authority.clone(),
                    identity: identity.clone(),
                })
                .collect(),
            capabilities: extension.capabilities.clone(),
        })
        .collect::<Vec<_>>();
    validate_extension_entries(&wire_extensions)?;
    let mut intake = intake_with_bytes(
        directory,
        FileCounts {
            programs: 1,
            models: 0,
            observations: 0,
            extensions: extensions.len(),
        },
        CheckInputs::default().dependent_bytes,
    )?;
    let document_source = intake.source_outside_budget(
        &check_source_file(Path::new(source), authority, name, "CheckSource"),
        "source",
        TOTAL_BYTES,
    )?;
    let catalog = if wire_extensions.is_empty() {
        None
    } else {
        Some(extension_catalog(&wire_extensions, &mut intake)?)
    };
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = fsl_replay::spine::DependencyInput::new(Vec::new()).map_err(|refusal| {
        RunCause::ClauseRequest {
            member: "libraries".to_owned(),
            reason: format!("{refusal:?}"),
        }
    })?;
    let request = fsl_replay::spine::NativeFenceRequest {
        original: document_source.source(),
        packages: &packages,
        dependencies: &dependencies,
        extensions: catalog
            .as_ref()
            .map(|catalog| fsl_replay::spine::ProfileCatalogInput {
                catalog,
                limits: fsl_semantics::library::bundle::ResolvedPackageLimits::default(),
            }),
        integer_division: None,
    };
    let ctx = fsl_replay_spine::route::route_ctx(
        intake.bounds(),
        filament_eval::StorageLimits::default(),
    );
    Ok(
        match fsl_replay::spine::check_native_fences(
            &request,
            fsl_replay::spine::CheckLimits::default(),
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok(report) => fsl_replay::OutcomeDocument::from_native_fences(&report.into_value()),
            Err(failure) => fsl_replay::OutcomeDocument::from_native_fence_failure(&failure),
        },
    )
}

/// Inspect a checked-package handoff and return the command's successful
/// `inspect` outcome. A refusal retains the handoff reader's typed error.
pub fn inspect_handoff(directory: &Path) -> fsl_replay::OutcomeDocument {
    inspect_handoff_with_operand(directory, &directory.to_string_lossy())
}

/// Inspect a checked-package handoff while retaining the caller's exact
/// directory operand for refusal loci.
pub fn inspect_handoff_with_operand(
    directory: &Path,
    operand: &str,
) -> fsl_replay::OutcomeDocument {
    inspect_handoff_result(
        crate::checked_handoff::verify(directory),
        directory,
        operand,
    )
}

fn inspect_handoff_result(
    result: std::result::Result<
        Box<filament_contract_model::CheckedPackageV2>,
        crate::checked_handoff::Error,
    >,
    directory: &Path,
    operand: &str,
) -> fsl_replay::OutcomeDocument {
    use filament_semantic_value::catalog::Category;
    use fsl_replay::{Operation, OutcomeDiagnostic, OutcomeDocument, OutcomeLocus};

    match result {
        Ok(_) => OutcomeDocument::new(Operation::Inspect, None, Category::Success),
        Err(error) => {
            let (member, pointer) = inspect_handoff_position(directory, &error);
            let locus = Some(OutcomeLocus::Input {
                operand: operand.to_owned(),
                member,
                pointer,
            });
            if let crate::checked_handoff::Error::Stopped(stop) = &error {
                let (code, cause) =
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
                return OutcomeDocument::new(Operation::Inspect, None, code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        Some(cause),
                        code.as_str(),
                        locus,
                        error.to_string(),
                    )
                    .with_details(Some(kernel_stop_details(stop)))]);
            }
            let category = if matches!(error, crate::checked_handoff::Error::Cancelled(_)) {
                Category::Incomplete
            } else {
                Category::Refusal
            };
            OutcomeDocument::new(Operation::Inspect, None, category).with_diagnostics(vec![
                OutcomeDiagnostic::new(None, error.code_name(), locus, error.to_string()),
            ])
        }
    }
}

fn inspect_handoff_category(
    error: &crate::checked_handoff::Error,
) -> filament_semantic_value::catalog::Category {
    use filament_semantic_value::catalog::Category;

    match error {
        crate::checked_handoff::Error::ReaderIncomplete(_)
        | crate::checked_handoff::Error::Stopped(_) => Category::Incomplete,
        _ => Category::Refusal,
    }
}
#[implements("FR-665-AC-5", "FR-665-AC-7")]
fn inspect_handoff_position(
    directory: &Path,
    error: &crate::checked_handoff::Error,
) -> (Option<String>, Option<String>) {
    use crate::checked_handoff::{Error, SelectionReadError};

    match error {
        Error::ReaderRefused(refusal) => (
            Some("checked-package.json".to_owned()),
            refusal
                .loci
                .first()
                .and_then(|locus| locus.path.as_ref())
                .map(ToString::to_string),
        ),
        Error::ReaderIncomplete(_) | Error::ReaderCatalogUnavailable(_) | Error::Stopped(_) => {
            (Some("checked-package.json".to_owned()), None)
        }
        Error::Read { path, .. } => {
            let path = Path::new(path);
            if path == directory {
                return (None, None);
            }
            let member = path
                .strip_prefix(directory)
                .ok()
                .map(|member| member.to_string_lossy().replace('\\', "/"));
            (member, None)
        }
        Error::Label { label } => (Some(label.clone()), None),
        Error::Sidecar(SelectionReadError::Format(_)) => (
            Some("selection.json".to_owned()),
            Some("/format".to_owned()),
        ),
        Error::Sidecar(SelectionReadError::Malformed(_)) => {
            (Some("selection.json".to_owned()), None)
        }
        Error::SelectionMismatch(_) => (Some("selection.json".to_owned()), None),
        Error::SourceDigestDiffers { path } => (Some(path.clone()), None),
        Error::SourceIdentityDiffers => (Some("checked-package.json".to_owned()), None),
        _ => (None, None),
    }
}

/// Read and validate a request, with the members `request` supplies beside the
/// request file, and its selected files without executing it (FR-640). Only
/// `path`, `limits` and `overrides` are read.
pub fn prepare_run(request: &RunRequest<'_>) -> std::result::Result<PreparedRun, Box<RunError>> {
    let cancel = request.cancel.cloned().unwrap_or_default();
    analyze::deadline::with_route_deadline(
        &cancel,
        std::time::Duration::from_millis(
            request.limits.deadline_ms(request.overrides.deadline_ms()),
        ),
        |deadline| prepare_selected(request.path, request.limits, &request.overrides, deadline),
    )
}

/// Prepare a split run with a controlled operation clock.
#[cfg(feature = "test-support")]
pub fn prepare_run_with_test_clock(
    request: &RunRequest<'_>,
    now: std::sync::Arc<dyn Fn(DeadlineCheckpoint) -> std::time::Duration + Send + Sync>,
) -> std::result::Result<PreparedRun, Box<RunError>> {
    let cancel = request.cancel.cloned().unwrap_or_default();
    let deadline = analyze::deadline::RouteDeadline::start_with_fake_now(
        &cancel,
        std::time::Duration::from_millis(
            request.limits.deadline_ms(request.overrides.deadline_ms()),
        ),
        now,
    );
    deadline.run(|deadline| prepare_selected(request.path, request.limits, &request.overrides, deadline))
}

#[implements("FR-287-AC-15")]
fn prepare_selected(
    path: &Path,
    limits: RunLimits,
    overrides: &RequestOverrides<'_>,
    deadline: &analyze::deadline::RouteDeadline<'_>,
) -> std::result::Result<PreparedRun, Box<RunError>> {
    let cancel = deadline.cancel();
    let mut sources = crate::Sources::default();
    execution::with_run_input(
        path,
        limits.request_bytes,
        request_shape::Family::RunReader,
        cancel,
        |directory, bytes, _| {
            deadline.shorten(analyze::deadline::request_milliseconds(bytes)?);
            prepare_run_bytes_with_sources(
                directory,
                bytes,
                limits.dependent_bytes,
                overrides,
                &mut sources,
                None,
                fsl_replay::ExecutionBackendChoice::Interpreter,
                cancel,
            )
            .map(|mut prepared| {
                match &mut prepared {
                    PreparedRun::Package(package) => package.deadline = Some(deadline.prepared()),
                    PreparedRun::TlLowering(lowering) => lowering.deadline = Some(deadline.prepared()),
                    PreparedRun::Clause(clause) => clause.deadline = Some(deadline.prepared().isolated()),
                    _ => {}
                }
                prepared
            })
        },
    )
    .map_err(|mut error| {
        error.sources = sources;
        error
    })
}

/// FR-312's request reader, returning the exact typed input the spine runs.
/// A refusal retains its located command cause.
pub type ClauseRunRequestRefusal = Box<RunError>;

/// Read a closed clause-run request and every selected file exactly once.
pub fn read_clause_run_request(
    path: &Path,
) -> std::result::Result<fsl_replay::spine::ClauseRunRequest, ClauseRunRequestRefusal> {
    let cancel = filament_exact::Cancel::new();
    analyze::deadline::with_route_deadline(
        &cancel,
        std::time::Duration::from_millis(analyze::deadline::DEFAULT_DEADLINE_MS),
        |deadline| {
            with_request(path, &cancel, |directory, bytes| {
                deadline.shorten(analyze::deadline::request_milliseconds(bytes)?);
                request_shape::admit(request_shape::Family::RunReader, bytes)?;
                read_clause_run_request_bytes(
                    directory,
                    bytes,
                    None,
                    &RequestOverrides::default(),
                    &cancel,
                )
            })
        },
    )
}

fn read_clause_run_request_bytes(
    directory: &Path,
    bytes: &[u8],
    dependent_bytes: Option<usize>,
    overrides: &RequestOverrides<'_>,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::spine::ClauseRunRequest> {
    let observation_override = overrides.observation_limits();
    overrides::admit(overrides::RunRoute::Clause, overrides)?;
    let request: wire::Request = request_with_overrides(bytes, overrides)?;
    // FR-1047: of the checks below, only a package's member refusals and the
    // extraction clause count come before the no-run-member refusal.
    if selects_no_run_member(&request) {
        if request.package.is_some() {
            package_run::validate_request(&request)?;
        }
        #[cfg(feature = "filament-extraction")]
        if let Some(program) = &request.program {
            check_extraction_clause_count(program)?;
        }
        return Err(request_shape::no_run_member());
    }
    let program = required_program(&request)?;
    #[cfg(feature = "filament-extraction")]
    if program.extraction.is_some() && request.package.is_some() {
        return Err(RunCause::ExtractionPackageConflict);
    }
    #[cfg(feature = "filament-extraction")]
    if program.extraction.is_some() && request.call.is_some() {
        return Err(RunCause::ExtractionRequiresRun);
    }
    #[cfg(feature = "filament-extraction")]
    check_extraction_clause_count(program)?;
    let clause = request
        .clause
        .as_ref()
        .ok_or_else(|| RunCause::ClauseRequest {
            member: "clause".to_owned(),
            reason: "missing clause run".to_owned(),
        })?;
    let value_limits = clause_value_limits(clause, overrides)?;
    if request.call.is_some() {
        return Err(RunCause::ClauseRequest {
            member: "call".to_owned(),
            reason: "call and clause are mutually exclusive".to_owned(),
        });
    }
    let counts = FileCounts {
        programs: request.libraries.len().saturating_add(1),
        models: request.models.len(),
        observations: clause
            .observations
            .values()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        extensions: request.extensions.len(),
    };
    let mut intake = match dependent_bytes {
        Some(maximum) => intake_with_bytes(directory, counts, maximum)?,
        None => intake(directory, counts)?,
    }
    .with_cancel(cancel);
    reject_current_parameters_before_sources(&mut intake, request.clause.as_ref())?;
    let source = intake.source(&program.source, "program.source")?;
    #[cfg(feature = "filament-extraction")]
    if let Some(extraction) = &program.extraction {
        let binding = &program.clauses[0];
        let context = fsl_source::clause_context(&binding.package, source.source())
            .map_err(|diagnostics| RunCause::InvalidQuireContext { diagnostics })?;
        let body_identity = fsl_foundation::SourceIdentity::new(
            extraction.body.authority.clone(),
            extraction.body.identity.clone(),
        );
        if program.inventory.is_some() {
            return read_filament_clause(
                directory,
                &mut intake,
                &request,
                clause,
                program,
                &source,
                overrides.spine_limits(),
                value_limits,
                observation_override,
                cancel,
            );
        }
        let extracted = match fsl_source::extract(
            source.source().clone(),
            &context,
            fsl_source::SourceSelection {
                clause_id: binding.clause.clone(),
                package: binding.package.clone(),
                body: body_identity,
            },
            fsl_source::SourceReadLimits::default(),
        ) {
            Ok(extracted) => extracted,
            Err(error) => return Err(extraction_failure(error)?),
        };
        return clause::read_extracted(
            &mut intake,
            &request,
            clause,
            source,
            extracted,
            overrides.spine_limits(),
            value_limits,
            observation_override,
        );
    } else {
        require_native_header(source.source())?;
    }
    #[cfg(not(feature = "filament-extraction"))]
    require_native_header(source.source())?;
    clause::read(
        &mut intake,
        &request,
        clause,
        source,
        overrides.spine_limits(),
        value_limits,
        observation_override,
    )
}

/// A clause the Quire record authors in a `filament` fence, run over its
/// bundle's model: the bundle is lowered to its domain package as `check
/// --fences` lowers it, and the fence's expression is run as the invariant of
/// the record's object type, with the request's own `clause` selecting the
/// object and snapshot.
#[cfg(feature = "filament-extraction")]
#[implements("FR-355-AC-4")]
fn read_filament_clause(
    directory: &Path,
    intake: &mut Intake<'_>,
    request: &wire::Request,
    clause: &wire::ClauseRun,
    program: &wire::Program,
    source: &FormalSource,
    limits: SpineLimits,
    value_limits: filament_exact::ValueLimits,
    observation_override: Option<fsl_semantics::model::observation::ObservationLimits>,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::spine::ClauseRunRequest> {
    let member = "program.inventory";
    let inventory = program
        .inventory
        .as_ref()
        .ok_or_else(|| RunCause::ClauseRequest {
            member: member.to_owned(),
            reason: "a filament clause runs over its bundle: name the bundle's alias and either \
                     its root, module_roots and artifacts or a package file"
                .to_owned(),
        })?;
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        cancel,
    );
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let (identity, record_id, package) = match &inventory.package {
        Some(file) => {
            let bytes = read_file_with_cancel(&directory.join(file), TOTAL_BYTES, cancel)?;
            let file: FencePackageFile = serde_json::from_slice(&bytes)?;
            if file.format != FENCE_PACKAGE_FORMAT {
                return Err(RunCause::ClauseRequest {
                    member: format!("{member}.package"),
                    reason: format!("expected {FENCE_PACKAGE_FORMAT}"),
                });
            }
            let record_id = file
                .artifacts
                .get(&program.source.file)
                .cloned()
                .ok_or_else(|| RunCause::ClauseRequest {
                    member: member.to_owned(),
                    reason: format!(
                        "program.source.file {:?} is not an artifact of the package file",
                        program.source.file
                    ),
                })?;
            let documents = file
                .documents
                .iter()
                .map(serde_json::to_vec)
                .collect::<std::result::Result<Vec<_>, _>>()?;
            let package = fsl_model_intake::package_input(
                documents.iter().map(Vec::as_slice),
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|failure| {
                model_read_failure(intake, failure, |refusal| {
                    RunCause::ModelPackageInput(Box::new(refusal))
                })
            })?;
            (file.identity, record_id, package)
        }
        None => {
            let root = inventory
                .root
                .as_deref()
                .ok_or_else(|| RunCause::ClauseRequest {
                    member: format!("{member}.root"),
                    reason: "names the bundle root, or a package file".to_owned(),
                })?;
            let artifact_paths: Vec<&str> =
                inventory.artifacts.iter().map(String::as_str).collect();
            let module_roots: Vec<&str> =
                inventory.module_roots.iter().map(String::as_str).collect();
            require_fence_inventory(&module_roots, &artifact_paths)?;
            let (root, loaded) = load_fence_artifacts(directory, root, &artifact_paths, cancel)?;
            let module_roots = resolve_module_roots(directory, &module_roots);
            let intake_artifacts: Vec<_> = loaded
                .iter()
                .map(|artifact| fsl_model_intake::ArtifactInput {
                    path: &artifact.path,
                    bytes: &artifact.bytes,
                })
                .collect();
            let admitted = fsl_model_intake::package_input_from_inventory(
                &root,
                &intake_artifacts,
                &module_roots,
                fsl_replay::spine::CheckLimits::default()
                    .spine
                    .model
                    .intake
                    .input_bytes,
                cancel,
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|failure| match failure {
                fsl_model_intake::InventoryPackageFailure::Stopped(stop) => ctx_stop(&ctx, stop),
                failure => RunCause::ClauseRequest {
                    member: member.to_owned(),
                    reason: failure.to_string(),
                },
            })?;
            let record = admitted
                .artifacts
                .get(&program.source.file)
                .ok_or_else(|| RunCause::ClauseRequest {
                    member: member.to_owned(),
                    reason: format!(
                        "program.source.file {:?} is not one of the inventory's artifacts",
                        program.source.file
                    ),
                })?;
            (admitted.identity.clone(), record.name.clone(), admitted.input)
        }
    };
    let owner = format!("ix://{identity}/{record_id}");
    let binding = program
        .clauses
        .first()
        .ok_or(RunCause::ExtractionClauseCount { actual: 0 })?;
    let parser = fsl_cst::ParserContext::new();
    if ![&inventory.alias, &binding.clause, &record_id]
        .into_iter()
        .all(|name| parser.admits_identifier(name))
    {
        return Err(RunCause::ClauseRequest {
            member: "program.clauses[0].clause".to_owned(),
            reason: "the inventory alias, the clause heading and the record id are each one FSL identifier"
                .to_owned(),
        });
    }
    let owner_source = fsl_foundation::Source::read(
        fsl_foundation::SourceIdentity::new("file", owner.clone()),
        source.source().path(),
        source.source().text().as_bytes(),
        source.source().text().len(),
    )
    .map_err(|diagnostic| RunCause::ClauseRequest {
        member: "program.source".to_owned(),
        reason: format!("{diagnostic:?}"),
    })?;
    let context = fsl_source::clause_context(&identity, &owner_source)
        .map_err(|diagnostics| RunCause::InvalidQuireContext { diagnostics })?;
    let fences = fsl_source::extract_filament_fences(
        &owner_source,
        &context,
        &identity,
        fsl_source::SourceReadLimits::default(),
    )
    .map_err(|error| extraction_failure(error).unwrap_or_else(|cause| cause))?;
    let body = fences
        .iter()
        .find(|fence| fence.clause == binding.clause)
        .map(|fence| fence.map.body().text().to_owned())
        .ok_or_else(|| RunCause::ClauseRequest {
            member: "program.clauses[0].clause".to_owned(),
            reason: format!(
                "the record has no filament fence under the clause {:?}",
                binding.clause
            ),
        })?;
    let tables = transition_table_functions(&parser, &inventory.alias, &package);
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model {alias} = {package:?};\n\
         {tables}\
         invariant {name} using v on {alias}::{record_id} at current {{\n{body}\n}}\n",
        alias = inventory.alias,
        package = identity,
        name = binding.clause,
        body = body,
    );
    // The record authored the clause, so a name it qualifies resolves through
    // the record's domain, as `check --fences` resolves it (FR-355, FR-366).
    let mut package = package;
    package.insert_record_clause(
        binding.clause.clone(),
        filament_checked::key::DeclarationKey {
            package: identity.clone(),
            node: owner,
        },
    );
    clause::read_inventory_unit(
        intake,
        request,
        clause,
        source,
        unit,
        package,
        limits,
        value_limits,
        observation_override,
    )
}

/// One `<machine>_transitions()` function per state machine of the package:
/// the machine's transitions as a closed set of rows a clause reads as data.
#[cfg(feature = "filament-extraction")]
fn transition_table_functions(
    parser: &fsl_cst::ParserContext,
    alias: &str,
    package: &fsl_model_intake::ModelPackageInput,
) -> String {
    use fsl_model_intake::{transition_tables, TRANSITION_ROW_SUFFIX};
    let mut functions = String::new();
    for (_, document) in package.iter() {
        for table in transition_tables(document.tree()) {
            if !parser.admits_identifier(&table.machine) {
                continue;
            }
            let row_type = format!("{alias}::{}{TRANSITION_ROW_SUFFIX}", table.machine);
            let rows: Vec<String> = table
                .rows
                .iter()
                .map(|row| transition_row_literal(&row_type, row))
                .collect();
            functions.push_str(&format!(
                "function {machine}_transitions using v(): Set<{row_type}>[0, {bound}] pure {{ set[{rows}] }}\n",
                machine = table.machine,
                bound = rows.len().max(1),
                rows = rows.join(", "),
            ));
        }
    }
    functions
}

/// One transition row as the record literal of its row type, each string
/// spelled as FSL's quoted text.
#[cfg(feature = "filament-extraction")]
fn transition_row_literal(row_type: &str, row: &fsl_model_intake::TransitionRow) -> String {
    let quoted = fsl_cst::token::encode_quoted;
    let guard = row
        .guard
        .as_ref()
        .map(|guard| format!(", guard: {}", quoted(guard)))
        .unwrap_or_default();
    format!(
        "{row_type} {{ fromState: {}, toState: {}, trigger: {}{guard} }}",
        quoted(&row.source),
        quoted(&row.target),
        quoted(&row.trigger)
    )
}

#[cfg(feature = "filament-extraction")]
fn extraction_failure(error: Box<fsl_source::Error>) -> Result<RunCause> {
    let code = error.code();
    let stage = match &error.cause {
        fsl_source::Cause::Preflight(_) => ExtractionFailureStage::Selection,
        fsl_source::Cause::Join(_)
            if error.extraction().is_some_and(|outcome| {
                outcome.availability.state != fsl_source::AvailabilityState::Available
            }) =>
        {
            ExtractionFailureStage::Quire
        }
        fsl_source::Cause::Join(_) => ExtractionFailureStage::Selection,
    };
    let original = error.original();
    let identity = original.identity();
    let selection = error.selection();
    let mut details = serde_json::Map::from_iter([
        (
            "original".to_owned(),
            serde_json::json!({
                "authority": identity.authority,
                "identity": identity.identity,
            }),
        ),
        (
            "path".to_owned(),
            serde_json::Value::String(original.path().to_owned()),
        ),
        (
            "body".to_owned(),
            serde_json::json!({
                "authority": selection.body.authority,
                "identity": selection.body.identity,
            }),
        ),
        (
            "binding".to_owned(),
            serde_json::json!({
                "clause": selection.clause_id,
                "package": selection.package,
            }),
        ),
    ]);
    if let Some(outcome) = error.extraction() {
        let mut value = serde_json::Map::from_iter([
            (
                "availability".to_owned(),
                serde_json::to_value(&outcome.availability).map_err(RunCause::Output)?,
            ),
            (
                "clause_text".to_owned(),
                serde_json::to_value(&outcome.clause_text).map_err(RunCause::Output)?,
            ),
            (
                "diagnostics".to_owned(),
                serde_json::to_value(&outcome.diagnostics).map_err(RunCause::Output)?,
            ),
        ]);
        if let Some(clauses) = &outcome.clauses {
            value.insert(
                "clauses".to_owned(),
                serde_json::to_value(clauses).map_err(RunCause::Output)?,
            );
        }
        details.insert("outcome".to_owned(), serde_json::Value::Object(value));
    }
    Ok(RunCause::ExtractionFailure {
        code,
        stage,
        details,
        message: error.to_string(),
    })
}

#[cfg(feature = "filament-extraction")]
#[implements("FR-267-AC-17")]
fn extraction_record(
    source: &fsl_replay::spine::ClauseRunSource,
    envelope: &serde_json::Value,
) -> Result<(
    fsl_replay::spine::ExtractionRecord,
    fsl_foundation::source_map::SourceMap,
)> {
    let fsl_replay::spine::ClauseRunSource::Extracted(extracted) = source else {
        return Err(RunCause::ClauseRequest {
            member: "program.extraction".to_owned(),
            reason: "extraction request did not produce an extracted source".to_owned(),
        });
    };
    let body_document = envelope
        .pointer("/request/program/extraction/body/document")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| RunCause::ClauseRequest {
            member: "program.extraction.body.document".to_owned(),
            reason: "missing body document identity".to_owned(),
        })?;
    let binding = envelope
        .pointer("/request/program/clauses/0")
        .and_then(serde_json::Value::as_object)
        .ok_or_else(|| RunCause::ClauseRequest {
            member: "program.clauses[0]".to_owned(),
            reason: "missing extraction binding".to_owned(),
        })?;
    let clause = binding
        .get("clause")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| RunCause::ClauseRequest {
            member: "program.clauses[0].clause".to_owned(),
            reason: "missing extraction clause".to_owned(),
        })?;
    let package = binding
        .get("package")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| RunCause::ClauseRequest {
            member: "program.clauses[0].package".to_owned(),
            reason: "missing extraction package".to_owned(),
        })?;
    let map = extracted.map();
    let original = map.original();
    let body = map.body();
    let outcome = extracted.extraction();
    let segments = map
        .segments()
        .iter()
        .map(|segment| fsl_replay::spine::ExtractionSegment {
            body_start: segment.body.start as u64,
            body_end: segment.body.end as u64,
            original_start: segment.original.start as u64,
            original_end: segment.original.end as u64,
        })
        .collect::<Vec<_>>();
    let segments = fsl_replay::spine::ExtractionSegments::new(segments).ok_or_else(|| {
        RunCause::ClauseRequest {
            member: "extraction.map.segments".to_owned(),
            reason: "an extraction map has at least one segment".to_owned(),
        }
    })?;
    let record = fsl_replay::spine::ExtractionRecord {
        original: fsl_replay::spine::ExtractionOriginal {
            authority: original.identity().authority.clone(),
            identity: original.identity().identity.clone(),
            path: original.path().to_owned(),
            bytes: original.text().as_bytes().to_vec(),
        },
        body: fsl_replay::spine::ExtractionBody {
            authority: body.identity().authority.clone(),
            identity: body.identity().identity.clone(),
            document: body_document.to_owned(),
            bytes: body.text().as_bytes().to_vec(),
        },
        binding: fsl_replay::spine::ExtractionBinding {
            clause: clause.to_owned(),
            package: package.to_owned(),
        },
        outcome: fsl_replay::spine::ExtractionOutcome {
            availability: outcome.availability.clone(),
            clause_text: outcome.clause_text.clone(),
            diagnostics: outcome.diagnostics.clone(),
            clauses: outcome.clauses.clone(),
        },
        map: fsl_replay::spine::ExtractionMap {
            region: fsl_replay::spine::ExtractionSpan {
                start: map.region().start as u64,
                end: map.region().end as u64,
            },
            segments,
        },
        original_regions: None,
    };
    Ok((record, map.clone()))
}

/// One compile job: the request file and what the caller supplies beside it.
pub struct CompileRequest<'a> {
    /// The request file. Relative dependent paths use its parent.
    pub path: &'a Path,
    /// The caller's request and dependent-file byte ceilings (FR-869);
    /// `None` uses the defaults.
    pub limits: Option<RunLimits>,
    /// Request members supplied beside the request file, including stage
    /// limits (FR-640, FR-869).
    pub overrides: RequestOverrides<'a>,
    /// A test observer passed through the complete emit route.
    #[cfg(feature = "test-support")]
    pub probe: Option<&'a std::cell::RefCell<dyn fsl_package::test_support::EmitProbe + 'a>>,
}

impl<'a> CompileRequest<'a> {
    /// The compile of the request at `path` with nothing supplied beside it.
    pub fn new(path: &'a Path) -> Self {
        Self {
            path,
            limits: None,
            overrides: RequestOverrides::default(),
            #[cfg(feature = "test-support")]
            probe: None,
        }
    }
}

/// Compile a `1-draft` source-only job through the spine once (FR-027),
/// retaining the actual core outcome document and package bytes. Failures
/// expose no partial artifact.
pub fn compile(request: &CompileRequest<'_>) -> std::result::Result<CompileOutcome, Box<RunError>> {
    compile_with_cancel(request, &filament_exact::Cancel::new())
}

/// Compile a request under the caller's cancellation handle and finite intake deadline.
pub fn compile_with_cancel(
    request: &CompileRequest<'_>,
    cancel: &filament_exact::Cancel,
) -> std::result::Result<CompileOutcome, Box<RunError>> {
    #[cfg(feature = "test-support")]
    let mut probe = request.probe.map(std::cell::RefCell::borrow_mut);
    analyze::deadline::with_route_deadline(
        cancel,
        std::time::Duration::from_millis(
            request
                .limits
                .unwrap_or_default()
                .deadline_ms(request.overrides.deadline_ms()),
        ),
        |deadline| {
            compile_outcome_inner(
                request.path,
                request.limits.unwrap_or_default(),
                &request.overrides,
                request.limits.is_some(),
                cancel,
                deadline,
                #[cfg(feature = "test-support")]
                probe
                    .as_mut()
                    .map(|probe| &mut **probe as &mut dyn fsl_package::test_support::EmitProbe),
            )
        },
    )
}

#[implements("FR-660-AC-3")]
fn extension_missing_member_locus(
    refusal: &fsl_replay::spine::CompileRefusal,
    request: &wire::CompileRequest,
    request_operand: &str,
) -> Option<fsl_replay::OutcomeLocus> {
    use fsl_semantics::library::extension::ExtensionRefusal;

    let (definition, input_pointer) = match refusal {
        fsl_replay::spine::CompileRefusal::Extension(ExtensionRefusal::MissingMember {
            definition,
            input_pointer,
            ..
        }) => (definition, input_pointer),
        _ => return None,
    };
    let source = request.extensions.iter().find(|extension| {
        extension.authority == definition.authority() && extension.identity == definition.identity()
    })?;
    Some(fsl_replay::OutcomeLocus::Input {
        operand: request_operand.to_owned(),
        member: Some(source.file.clone()),
        pointer: Some(input_pointer.clone()),
    })
}

/// The storage a compile runs on and the setting a denied charge names. A handoff
/// request states its own allowance (FR-255-AC-16).
fn compile_storage(request: &wire::CompileRequest) -> (u64, &'static str) {
    let join = request
        .handoff
        .as_ref()
        .and_then(|handoff| handoff.native_join.as_ref());
    match join {
        Some(owner) => (
            owner.storage,
            fsl_foundation::Setting::I2NativeJoinStorage.name(),
        ),
        None => (
            fsl_replay_spine::route::DEFAULT_BUILDER_BYTES,
            fsl_replay_spine::route::BUILDER_BYTES_SETTING,
        ),
    }
}

#[implements("FR-287-AC-15")]
fn compile_outcome_inner(
    path: &Path,
    run_limits: RunLimits,
    overrides: &RequestOverrides<'_>,
    request_limit_is_configured: bool,
    cancel: &filament_exact::Cancel,
    deadline: &analyze::deadline::RouteDeadline<'_>,
    #[cfg(feature = "test-support")] mut probe: Option<
        &mut dyn fsl_package::test_support::EmitProbe,
    >,
) -> std::result::Result<CompileOutcome, Box<RunError>> {
    let operation = fsl_replay::Operation::Package;
    let maximum = run_limits.request_bytes;
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        cancel,
    );
    let result = with_request_limits(operation, path, maximum, cancel, move |directory, bytes| {
        request_shape::admit(request_shape::Family::Compile, bytes)?;
        overrides::admit(overrides::RunRoute::Compile, overrides)?;
        let request: wire::CompileRequest = request_with_overrides(bytes, overrides)?;
        let (bound, setting) = compile_storage(&request);
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, bound);
        let exec = fsl_foundation::exec::Exec::route_root(
            &bounds,
            fsl_foundation::exec::StorageOwner::new(storage.clone(), setting),
        );
        deadline.shorten(request.deadline_ms);
        // FR-767: a malformed or unknown law refuses before any file is read.
        let integer_division = request_integer_division(request.integer_division.clone())?;
        if !request.program.sources.is_empty()
            && request_call_site(
                request.call_site.as_ref(),
                request.program.sources.len(),
                &bounds,
                &storage,
                |stop| stop_cause(stop, |stop| exec.stop_record(stop)),
            )?
            .is_some()
            && fsl_semantics::library::LibraryName::new(
                request.program.sources[0].identity.identity.as_str(),
            )
            .is_err()
        {
            return Err(RunCause::ClauseRequest {
                member: "call_site".to_owned(),
                reason: "program identity must be a library identity".to_owned(),
            });
        }
        validate_extension_entries(&request.extensions)?;
        if let Some(handoff) = &request.handoff {
            validate_handoff_request(handoff, request.program.sources.len())?;
            let destination = directory.join(&handoff.directory);
            if destination.exists() {
                return Err(RunCause::ClauseRequest {
                    member: "handoff.directory".to_owned(),
                    reason: format!("{} already exists", destination.display()),
                });
            }
        }
        let output = match (&request.output, overrides.output) {
            (Some(_), Some(_)) => return Err(RunCause::OutputGivenTwice),
            (Some(member), None) => Some(directory.join(&member.package)),
            (None, supplied) => supplied.map(Path::to_path_buf),
        };
        if let (Some(handoff), Some(output)) = (&request.handoff, &output) {
            let handoff_directory = directory.join(&handoff.directory);
            if resolved_path_for_comparison(output)
                .zip(resolved_path_for_comparison(&handoff_directory))
                .is_some_and(|(output, handoff)| output.starts_with(&handoff))
            {
                return Err(RunCause::ClauseRequest {
                    member: "output and handoff".to_owned(),
                    reason: format!(
                        "output path {} is inside handoff directory {}",
                        output.display(),
                        handoff_directory.display()
                    ),
                });
            }
        }
        if request.program.extraction {
            return Err(RunCause::ExtractionRequiresRun);
        }
        if request.program.sources.is_empty() {
            return Err(RunCause::EmptyCompileProgram);
        }
        let counts = FileCounts {
            // A library source is a program source a `1-draft` program
            // imports, and counts toward the same file limits (FR-027).
            programs: request
                .libraries
                .as_ref()
                .map_or(0, Vec::len)
                .saturating_add(request.program.sources.len()),
            models: request.models.as_ref().map_or(0, Vec::len),
            observations: 0,
            extensions: request.extensions.len(),
        };
        let dependent_limit = if request_limit_is_configured {
            DependentLimit::CallerConfigured
        } else {
            DependentLimit::Fixed
        };
        let mut intake = intake_with_limit(
            directory,
            counts,
            run_limits.dependent_bytes,
            Some(dependent_limit),
            Some(&exec),
        )?;
        if request_call_site(
            request.call_site.as_ref(),
            request.program.sources.len(),
            intake.bounds(),
            intake.storage(),
            |stop| intake.stop(stop),
        )?
        .is_some()
            && fsl_semantics::library::LibraryName::new(
                request.program.sources[0].identity.identity.as_str(),
            )
            .is_err()
        {
            return Err(RunCause::ClauseRequest {
                member: "call_site".to_owned(),
                reason: "program identity must be a library identity".to_owned(),
            });
        }
        // Every unit's edition is decided before any model is read: a
        // `1-draft` program takes domain packages only, and a request
        // selecting a native rule model for it refuses whatever state the
        // model files are in.
        let mut sources = Vec::with_capacity(request.program.sources.len());
        for (index, selection) in request.program.sources.iter().enumerate() {
            let source = intake.source(selection, &format!("program.sources[{index}].source"))?;
            require_native_header(source.source())?;
            sources.push(source);
        }
        if sources.len() == 1
            && fsl_model_intake::is_model_unit_source(sources[0].source().text().as_bytes())
        {
            overrides::admit(overrides::RunRoute::ModelUnitCompile, overrides)?;
            for (member, present) in [
                ("models", request.models.is_some()),
                ("libraries", request.libraries.is_some()),
                ("clocks", request.clocks.is_some()),
                ("handoff", request.handoff.is_some()),
                (
                    "refinement_internals",
                    request.refinement_internals.is_some(),
                ),
                ("integer_division", request.integer_division.is_some()),
                ("call_site", request.call_site.is_some()),
            ] {
                if present {
                    return Err(RunCause::ClauseRequest {
                        member: member.to_owned(),
                        reason: "a model unit compiles only its own declarations".to_owned(),
                    });
                }
            }
            let compiled = compile_formal_model_unit(&intake, &sources[0])?;
            deadline.poll();
            poll_cancel(cancel)?;
            let document = fsl_replay::OutcomeDocument::new(
                fsl_replay::Operation::Package,
                Some(fsl_replay::OutcomeStage::I1),
                filament_semantic_value::catalog::Category::Success,
            );
            let mut outcome = CompileOutcome {
                artifact: CompileArtifact::ModelUnit(compiled),
                document,
                handoff_compiled: None,
                handoff_temporal_selections: Vec::new(),
                handoff_extension_catalog: None,
                sources: crate::Sources::default(),
            };
            outcome.sources = crate::Sources::from_sources(intake.sources.iter().cloned());
            let written = output
                .as_deref()
                .map(|output| output.to_string_lossy().into_owned());
            if let Some(output) = &output {
                output_file::write_new_file_cancellable(
                    output,
                    outcome.artifact.bytes(),
                    cancel,
                    &|| deadline.poll_at(analyze::deadline::DeadlineCheckpoint::FileStaging),
                    &|| deadline.poll(),
                )?;
            }
            outcome.document =
                outcome
                    .document
                    .with_packaged(outcome.artifact.bytes().len(), written, None);
            return Ok(outcome);
        }
        if request.models.is_none() {
            return Err(RunCause::ClauseRequest {
                member: "models".to_owned(),
                reason: "is required for a complete-V1 program".to_owned(),
            });
        }
        let request_operand = path.to_string_lossy().into_owned();
        let mut outcome = complete(
            &request,
            &request_operand,
            &mut intake,
            &sources,
            overrides.limits.map(|_| overrides.spine_limits()).as_ref(),
            integer_division,
            #[cfg(feature = "test-support")]
            probe.take(),
        )?;
        outcome.sources = crate::Sources::from_sources(intake.sources.iter().cloned());
        poll_cancel(cancel)?;
        let staged_handoff = if let Some(handoff) = &request.handoff {
            let compiled =
                outcome
                    .handoff_compiled
                    .take()
                    .ok_or_else(|| RunCause::ClauseRequest {
                        member: "handoff".to_owned(),
                        reason: "requires a single program object".to_owned(),
                    })?;
            Some((
                directory.join(&handoff.directory),
                stage_compile_handoff(
                    directory,
                    &request,
                    handoff,
                    outcome.artifact.bytes(),
                    compiled,
                    std::mem::take(&mut outcome.handoff_temporal_selections),
                    outcome.handoff_extension_catalog.as_ref(),
                    &intake,
                )?,
            ))
        } else {
            None
        };
        let written = output
            .as_deref()
            .map(|output| output.to_string_lossy().into_owned());
        let staged_package = output
            .as_deref()
            .map(|output| output_file::stage_new_file(output, outcome.artifact.bytes(), cancel))
            .transpose()?;
        // The entire package and handoff are staged before this publication
        // decision. A late cancellation cannot turn a committed pair into
        // a stopped outcome or publish only one of the requested artifacts.
        deadline.poll();
        poll_cancel(cancel)?;
        if let Some(package) = &staged_package {
            package.publish()?;
        }
        if let Some((directory, handoff)) = staged_handoff {
            if let Err(error) = handoff.publish(&directory) {
                if let Some(package) = &staged_package {
                    package.rollback();
                }
                return Err(handoff_write_cause(error, &intake));
            }
        }
        let handoff = request.handoff.as_ref().map(|handoff| {
            directory
                .join(&handoff.directory)
                .to_string_lossy()
                .into_owned()
        });
        outcome.document =
            outcome
                .document
                .with_packaged(outcome.artifact.bytes().len(), written, handoff);
        Ok(outcome)
    });
    if request_limit_is_configured {
        result
    } else {
        result.map_err(|mut error| {
            if let RunCause::Limit(IntakeLimitKind::RequestBytes { maximum }) = &error.cause {
                error.cause =
                    RunCause::Limit(IntakeLimitKind::FixedRequestBytes { maximum: *maximum });
            }
            error
        })
    }
}

/// Resolve existing path components before normalizing `..`, so a symlinked
/// parent keeps the same meaning it will have when the output is opened. The
/// final output path may not exist yet, so unresolved components remain lexical.
fn resolved_path_for_comparison(path: &Path) -> Option<PathBuf> {
    use std::path::Component;

    let mut resolved = if path.is_absolute() {
        PathBuf::new()
    } else {
        std::env::current_dir().ok()?
    };
    for component in path.components() {
        match component {
            Component::Prefix(prefix) => resolved.push(prefix.as_os_str()),
            Component::RootDir => resolved.push(component.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                resolved.pop();
            }
            Component::Normal(name) => {
                let candidate = resolved.join(name);
                resolved = match std::fs::canonicalize(&candidate) {
                    Ok(canonical) => canonical,
                    Err(error)
                        if matches!(
                            error.kind(),
                            std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                        ) =>
                    {
                        candidate
                    }
                    Err(_) => return None,
                };
            }
        }
    }
    Some(resolved)
}

/// Reject malformed FR-665 handoff selections before opening selected inputs.
fn validate_handoff_request(handoff: &wire::Handoff, source_count: usize) -> Result<()> {
    use std::path::Component;

    let path = Path::new(&handoff.directory);
    if handoff.directory.is_empty()
        || path.components().any(|component| {
            matches!(
                component,
                Component::ParentDir | Component::RootDir | Component::Prefix(_)
            )
        })
    {
        return Err(RunCause::ClauseRequest {
            member: "handoff.directory".to_owned(),
            reason: "must name a directory beneath the compile request directory".to_owned(),
        });
    }
    if handoff.package_name.is_empty() {
        return Err(RunCause::ClauseRequest {
            member: "handoff.package_name".to_owned(),
            reason: "must not be empty".to_owned(),
        });
    }
    if source_count != 1 {
        return Err(RunCause::ClauseRequest {
            member: "handoff".to_owned(),
            reason: "requires exactly one program source".to_owned(),
        });
    }
    if handoff.native_join.is_none() {
        return Err(RunCause::ClauseRequest {
            member: "handoff.native_join".to_owned(),
            reason: "is required".to_owned(),
        });
    }
    decode_handoff_execution_points(handoff)?;
    Ok(())
}

fn decode_handoff_execution_points(
    handoff: &wire::Handoff,
) -> Result<fsl_replay::spine::StateClauseExecutionPoints> {
    let mut points = fsl_replay::spine::StateClauseExecutionPoints::new();
    for (name, value) in &handoff.execution_points {
        let point: filament_contract_model::ExecutionPoint = serde_json::from_value(value.clone())
            .map_err(|error| RunCause::ClauseRequest {
                member: format!("handoff.execution_points/{name}"),
                reason: error.to_string(),
            })?;
        points.insert(name.clone(), point);
    }
    Ok(points)
}

/// Write FR-665's checked-package handoff from the exact compilation result.
fn stage_compile_handoff(
    directory: &Path,
    request: &wire::CompileRequest,
    handoff: &wire::Handoff,
    package_bytes: &[u8],
    compiled: crate::package_inputs::EmittedPackageInputs,
    temporal_selections: Vec<crate::package_inputs::ClockSelection>,
    definition_catalog: Option<&fsl_semantics::library::bundle::DefinitionCatalog>,
    intake: &Intake<'_>,
) -> Result<crate::checked_handoff::StagedTree> {
    let source_path = directory.join(&request.program.sources[0].file);
    let models = request
        .models
        .as_deref()
        .unwrap_or_default()
        .iter()
        .map(|model| directory.join(&model.source.file))
        .collect();
    let libraries = request
        .libraries
        .as_deref()
        .unwrap_or_default()
        .iter()
        .map(|library| {
            (
                library.identity.clone(),
                directory.join(&library.source.file),
            )
        })
        .collect();
    let emit = crate::package_inputs::Request {
        source: source_path,
        package_name: handoff.package_name.clone(),
        models,
        libraries,
        execution_points: None,
        temporal_selections,
        out: None,
    };
    let corpus = match handoff.corpus {
        wire::HandoffCorpus::None => crate::checked_handoff::Corpus::None,
        wire::HandoffCorpus::Standard => crate::checked_handoff::Corpus::Standard,
    };
    let writer_request = crate::checked_handoff::CheckedHandoffRequest {
        emit,
        corpus,
        bounds: intake.bounds().clone(),
        storage: intake.storage().clone(),
    };
    crate::checked_handoff::stage_compiled_from_command(
        &writer_request,
        &directory.join(&handoff.directory),
        compiled,
        package_bytes,
        &request.program.sources[0].file,
        definition_catalog,
    )
    .map_err(|error| handoff_write_cause(error, intake))
}

fn handoff_write_cause(error: crate::checked_handoff::Error, intake: &Intake<'_>) -> RunCause {
    match error {
        crate::checked_handoff::Error::Cancelled(cause) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(cause)))
        }
        crate::checked_handoff::Error::Stopped(stop) => intake.stop(stop),
        error => RunCause::ClauseRequest {
            member: "handoff".to_owned(),
            reason: error.to_string(),
        },
    }
}

/// Whether a request's selected model uses a supported source or package format.
#[ix_trace_rs::string_edge]
fn is_model_input_format(model: &wire::Model) -> bool {
    matches!(
        model.format.as_str(),
        DOMAIN_PACKAGE_PROFILE | MODEL_UNIT_FORMAT
    )
}

/// Refuse a header language or edition the spine does not admit, at the declared literal.
#[ix_trace_rs::string_edge]
fn require_native_header(source: &Source) -> Result<()> {
    if let Some(declared) = fsl_cst::declared_language(source.text()) {
        if declared.language != "ix:native" {
            return Err(RunCause::Native(fsl_foundation::diagnostic::error(
                source,
                Code::UnknownLanguage,
                fsl_foundation::Phase::Source,
                declared.span.start,
                declared.span.end,
                format!(
                    "{} declares language {:?}; this command reads \"ix:native\"",
                    source.path(),
                    declared.language
                ),
            )));
        }
    }
    if let Some(declared) = fsl_cst::declared_edition(source.text()) {
        if !fsl_cst::EDITIONS
            .iter()
            .any(|edition| *edition == declared.edition)
        {
            return Err(RunCause::Native(fsl_foundation::diagnostic::error(
                source,
                Code::UnknownEdition,
                fsl_foundation::Phase::Profile,
                declared.span.start,
                declared.span.end,
                format!(
                    "{} declares edition {:?}; this command reads {:?}",
                    source.path(),
                    declared.edition,
                    fsl_cst::EDITIONS.join(", ")
                ),
            )));
        }
    }
    Ok(())
}

fn model_unit_refusal(source: &Source, diagnostic: fsl_forms::cst::CompleteDiagnostic) -> RunCause {
    let span = diagnostic
        .byte_span()
        .unwrap_or(fsl_foundation::Span { start: 0, end: 0 });
    let code = Code::from_code(diagnostic.code.as_str()).unwrap_or(Code::InvalidModelBinding);
    let native = fsl_foundation::diagnostic::error(
        source,
        code,
        diagnostic.phase,
        span.start,
        span.end,
        diagnostic.message.clone(),
    );
    RunCause::ModelUnit(Box::new(ModelUnitFailure {
        native,
        diagnostic: Box::new(diagnostic),
    }))
}

fn model_unit_outcome_diagnostic(
    diagnostic: &fsl_forms::cst::CompleteDiagnostic,
) -> fsl_replay::OutcomeDiagnostic {
    let locus = diagnostic
        .source_region()
        .map(fsl_replay::OutcomeLocus::of_region);
    fsl_replay::OutcomeDiagnostic::new(
        Some(diagnostic.cause().as_str()),
        diagnostic.code.as_str(),
        locus,
        diagnostic.message.clone(),
    )
    .with_source_label(diagnostic.cause().identity_label())
}

fn compile_formal_model_unit(
    intake: &Intake<'_>,
    source: &FormalSource,
) -> std::result::Result<fsl_model_intake::CompiledModelUnit, RunCause> {
    let parsed = fsl_forms::cst::parse_source(
        intake.parser_context(),
        source.source().clone(),
        fsl_cst::SyntaxLimits::default(),
    )
    .map_err(|diagnostic| model_unit_refusal(source.source(), *diagnostic))?;
    fsl_model_intake::compile_model_unit_with_causes(
        &parsed,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        intake.bounds(),
        intake.storage(),
    )
    .map_err(|failure| match failure {
        fsl_model_intake::CompileFailure::Stopped(stop) => intake.stop(stop),
        fsl_model_intake::CompileFailure::Diagnostics(diagnostics) => diagnostics
            .into_iter()
            .next()
            .map(|diagnostic| model_unit_refusal(source.source(), diagnostic))
            .unwrap_or_else(|| RunCause::ClauseRequest {
                member: "models".to_owned(),
                reason: "model-unit compilation returned no diagnostic".to_owned(),
            }),
    })
}

/// The run's cause for a model package `failure` met while reading the
/// selected models: a refusal by `refused`, a stop as the run's stop.
fn model_read_failure(
    intake: &Intake<'_>,
    failure: fsl_semantics::model::intake::ReadFailure,
    refused: impl FnOnce(fsl_semantics::model::normalize::ModelRefusal) -> RunCause,
) -> RunCause {
    match failure {
        fsl_semantics::model::intake::ReadFailure::Refused(refusal) => refused(refusal),
        fsl_semantics::model::intake::ReadFailure::Stopped(stop) => intake.stop(stop),
    }
}

fn malformed_model_unit_format(source: &Source) -> RunCause {
    model_unit_format_refusal(
        source,
        "a native model unit was selected as a semantic-ir/2.0.0 document",
    )
}

#[implements("NFR-141-AC-5")]
#[implements("NFR-141-AC-30")]
fn package_input_from_formal_sources(
    intake: &Intake<'_>,
    selections: &[(String, PathBuf)],
    sources: &[FormalSource],
) -> Result<fsl_semantics::model::intake::ModelPackageInput> {
    let refused =
        |refusal: fsl_semantics::model::normalize::ModelRefusal| RunCause::ClauseRequest {
            member: "models".to_owned(),
            reason: refusal.detail,
        };
    let mut packages = fsl_semantics::model::intake::ModelPackageInput::new();
    for ((selected_identity, selected_path), source) in selections.iter().zip(sources) {
        let bytes = if fsl_model_intake::is_model_unit_source(source.source().text().as_bytes()) {
            let relative_path = selected_path
                .file_name()
                .and_then(|name| name.to_str())
                .ok_or_else(|| RunCause::ClauseRequest {
                    member: "models".to_owned(),
                    reason: "a model-unit source needs a relative file name".to_owned(),
                })?;
            let model_source = Source::read_typed(
                source.source().identity().clone(),
                relative_path,
                source.source().text().as_bytes(),
                fsl_cst::SyntaxLimits::default().source_bytes,
            )
            .map_err(|_refusal| RunCause::ClauseRequest {
                member: "models".to_owned(),
                reason: "model-unit source could not be re-read with a relative path".to_owned(),
            })?;
            fsl_model_intake::package_input_from_sources(
                [(selected_identity.as_str(), &model_source)],
                intake.bounds(),
                intake.storage(),
            )
            .map_err(|failure| model_read_failure(intake, failure, refused))?
        } else {
            fsl_model_intake::package_input(
                [source.source().text().as_bytes()],
                intake.bounds(),
                intake.storage(),
            )
            .map_err(|failure| model_read_failure(intake, failure, refused))?
        };
        packages
            .append(bytes)
            .map_err(|identity| RunCause::ClauseRequest {
                member: "models".to_owned(),
                reason: format!("two supplied model documents select {identity:?}"),
            })?;
    }
    Ok(packages)
}

#[ix_trace_rs::string_edge]
fn package_input_from_selected_models(
    intake: &Intake<'_>,
    models: &[wire::Model],
    sources: &[FormalSource],
) -> Result<fsl_semantics::model::intake::ModelPackageInput> {
    let documents = models
        .iter()
        .zip(sources)
        .map(|(model, source)| {
            let bytes = source.source().text().as_bytes();
            match model.format.as_str() {
                MODEL_UNIT_FORMAT => {
                    if !fsl_model_intake::is_model_unit_source(bytes) {
                        return Err(model_unit_format_refusal(
                            source.source(),
                            "native-model-unit/1 requires a model unit with a domain identity",
                        ));
                    }
                    compile_formal_model_unit(intake, source)
                        .map(|compiled| compiled.bytes().to_vec())
                }
                DOMAIN_PACKAGE_PROFILE => {
                    if fsl_model_intake::is_model_unit_source(bytes) {
                        return Err(malformed_model_unit_format(source.source()));
                    }
                    Ok(bytes.to_vec())
                }
                _ => Err(RunCause::CompleteSelection(CompleteSelection::NativeModels)),
            }
        })
        .collect::<Result<Vec<_>>>()?;
    fsl_model_intake::package_input(
        documents.iter().map(Vec::as_slice),
        intake.bounds(),
        intake.storage(),
    )
    .map_err(|failure| {
        model_read_failure(intake, failure, |refusal| {
            RunCause::ModelPackageInput(Box::new(refusal))
        })
    })
}

fn model_unit_format_refusal(source: &Source, message: &str) -> RunCause {
    let text = source.text();
    let start = text.find("domain").unwrap_or(0);
    let end = text[start..]
        .find(';')
        .map_or(start, |offset| start + offset + 1);
    let diagnostic = *fsl_forms::cst::diagnostic::error(
        source,
        fsl_forms::cst::CompleteCode::InvalidModelBinding,
        fsl_forms::cst::CompleteCause::MalformedDeclaration,
        fsl_foundation::Phase::Parse,
        start,
        end,
        message,
    );
    model_unit_refusal(source, diagnostic)
}

/// Spine-compile a `1-draft` program. Each selected model is a domain
/// package document (format [`DOMAIN_PACKAGE_PROFILE`], the Semantic IR
/// contract it is admitted under), read under its source reference and handed
/// to the spine as FR-056's package input; the program's `model`
/// declarations select from it. Native rule models and clause bindings
/// select native constructs, which a complete-V1 program does not take. The
/// program's `document` and `formal_revision` were validated when intake
/// read it; the v2 wire has no member for them, so they do not reach the
/// bytes (FR-027 Outputs).
fn complete(
    request: &wire::CompileRequest,
    request_operand: &str,
    intake: &mut Intake<'_>,
    sources: &[FormalSource],
    supplied_limits: Option<&fsl_replay::spine::SpineLimits>,
    integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    #[cfg(feature = "test-support")] probe: Option<&mut dyn fsl_package::test_support::EmitProbe>,
) -> Result<CompileOutcome> {
    let limits = supplied_limits.copied().unwrap_or_default();
    if sources.len() == 1 {
        return complete_single(
            request,
            request_operand,
            intake,
            &sources[0],
            limits,
            integer_division,
            #[cfg(feature = "test-support")]
            probe,
        );
    }
    complete_units(
        request,
        request_operand,
        intake,
        sources,
        limits,
        integer_division,
        #[cfg(feature = "test-support")]
        probe,
    )
}

fn complete_single(
    request: &wire::CompileRequest,
    request_operand: &str,
    intake: &mut Intake<'_>,
    source: &FormalSource,
    limits: fsl_replay::spine::SpineLimits,
    integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    #[cfg(feature = "test-support")] probe: Option<&mut dyn fsl_package::test_support::EmitProbe>,
) -> Result<CompileOutcome> {
    complete_sources(
        request,
        request_operand,
        intake,
        Units::One(source),
        limits,
        integer_division,
        #[cfg(feature = "test-support")]
        probe,
    )
}

/// Compile FR-480's ordered program-unit list as one checked package.
fn complete_units(
    request: &wire::CompileRequest,
    request_operand: &str,
    intake: &mut Intake<'_>,
    sources: &[FormalSource],
    limits: fsl_replay::spine::SpineLimits,
    integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    #[cfg(feature = "test-support")] probe: Option<&mut dyn fsl_package::test_support::EmitProbe>,
) -> Result<CompileOutcome> {
    complete_sources(
        request,
        request_operand,
        intake,
        Units::List(sources),
        limits,
        integer_division,
        #[cfg(feature = "test-support")]
        probe,
    )
}

/// The source operand of a compile: one source or an ordered unit list.
enum Units<'a> {
    One(&'a FormalSource),
    List(&'a [FormalSource]),
}

/// Shared request, dependency, parsing, and emission pipeline for one source
/// and an ordered source-unit list. Only the spine's single-unit versus
/// multi-unit entry points vary by the operand.
#[implements("FR-277-AC-4")]
fn complete_sources(
    request: &wire::CompileRequest,
    request_operand: &str,
    intake: &mut Intake<'_>,
    units: Units<'_>,
    limits: fsl_replay::spine::SpineLimits,
    integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    #[cfg(feature = "test-support")] mut probe: Option<
        &mut dyn fsl_package::test_support::EmitProbe,
    >,
) -> Result<CompileOutcome> {
    let (sources, unit_list) = match units {
        Units::One(source) => (std::slice::from_ref(source), false),
        Units::List(sources) => (sources, true),
    };
    check_sources(
        request,
        Some(request_operand),
        intake,
        sources,
        unit_list,
        limits,
        integer_division,
        None,
        SourceClockSelections::Complete,
        |intake,
         checked,
         selections,
         points,
         packages,
         _,
         libraries,
         models,
         inventory,
         extension_catalog,
         failure| {
            let cancel = intake.cancel.clone();
            #[cfg(feature = "test-support")]
            let result = if let Some(probe) = probe.as_mut() {
                fsl_replay::spine::package_with_temporal_selections_and_probe(
                    &checked,
                    selections,
                    limits.package,
                    &cancel,
                    *probe,
                )
            } else {
                fsl_replay::spine::package_with_temporal_selections(
                    &checked,
                    selections,
                    limits.package,
                    &cancel,
                )
            };
            #[cfg(not(feature = "test-support"))]
            let result = fsl_replay::spine::package_with_temporal_selections(
                &checked,
                selections,
                limits.package,
                &cancel,
            );
            let document = fsl_replay::OutcomeDocument::from_package(&result);
            let emitted = result.map_err(failure)?.into_value();
            if let Some(selection) = request_call_site(
                request.call_site.as_ref(),
                sources.len(),
                intake.bounds(),
                intake.storage(),
                |stop| intake.stop(stop),
            )? {
                let program_identity = package_name(sources[0].source().identity());
                fsl_replay::locate_in_checked(
                    &checked,
                    &program_identity,
                    &selection,
                    &intake.exec(),
                )
                .map_err(|refusal| match *refusal {
                    fsl_replay::CallSiteRefusal::KernelStop(stop) => RunCause::SpineRun(Box::new(
                        fsl_replay::spine::RunRefusal::KernelStop(stop),
                    )),
                    refusal => RunCause::CallSite(Box::new(refusal)),
                })?;
            }
            let artifact = CompileArtifact::Package(emitted.package().clone());
            let handoff_temporal_selections = if request.handoff.is_some() {
                handoff_clock_selections(&checked, selections).map_err(|refusal| {
                    failure(fsl_replay::spine::FrontEndFailure::Refused(refusal))
                })?
            } else {
                Vec::new()
            };
            let handoff_compiled = if request.handoff.is_some() {
                Some(crate::package_inputs::EmittedPackageInputs {
                    source: sources[0].source().text().as_bytes().to_vec(),
                    models,
                    libraries,
                    packages,
                    points,
                    checked,
                    inventory: inventory.ok_or(RunCause::AnalyzeFault)?,
                    emit: limits.package.emit(),
                    emitted,
                })
            } else {
                None
            };
            Ok(CompileOutcome {
                artifact,
                document,
                handoff_compiled,
                handoff_temporal_selections,
                handoff_extension_catalog: request
                    .handoff
                    .as_ref()
                    .map(|_| extension_catalog.clone()),
                sources: crate::Sources::default(),
            })
        },
    )
}

/// Rebuild the emit command's clause-name clock selections from the exact
/// checked declarations selected by FR-640's clock-name map.
fn handoff_clock_selections(
    checked: &fsl_replay::spine::CheckedUnit,
    selections: &[fsl_package_base::TemporalClockSelection],
) -> std::result::Result<
    Vec<crate::package_inputs::ClockSelection>,
    Box<fsl_replay::spine::CompileRefusal>,
> {
    let graph = checked.package().checker_record();
    // A selection the model derives is derived again on read, so it is not
    // written (FR-640): a hyper clause over two models has one for each trace.
    let derived = fsl_replay::spine::request_model_selections(checked.package())?;
    let mut named: Vec<crate::package_inputs::ClockSelection> = Vec::new();
    for selection in selections {
        let (_, _, _, selection_span, selection_trace) =
            fsl_package_base::internal::temporal_clock_selection_fields(selection);
        let (selection_clock, _, _, _, _) =
            fsl_package_base::internal::temporal_clock_selection_fields(selection);
        if selection_trace.is_some()
            && derived.iter().any(|held| {
                let (held_clock, _, _, held_span, held_trace) =
                    fsl_package_base::internal::temporal_clock_selection_fields(held);
                held_span == selection_span
                    && held_trace == selection_trace
                    && held_clock == selection_clock
            })
        {
            continue;
        }
        let name = graph
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| {
                graph
                    .temporal_clause_facts_of(node)
                    .is_some_and(|facts| facts.span() == selection_span)
            })
            .map(|node| node.clause().name().to_owned())
            .or_else(|| {
                graph
                    .checked()
                    .protocols()
                    .iter()
                    .flat_map(|protocol| {
                        let facts = graph.protocol_facts_of(protocol);
                        protocol
                            .obligations()
                            .compensations()
                            .iter()
                            .enumerate()
                            .map(move |(index, template)| (template, facts, index))
                    })
                    .find(|(_, facts, index)| {
                        facts
                            .and_then(|facts| facts.compensation_span(*index))
                            .is_some_and(|span| span == selection_span)
                    })
                    .map(|(template, _, _)| template.name().to_owned())
            })
            .or_else(|| {
                graph
                    .checked()
                    .hyper_clauses()
                    .iter()
                    .find(|hyper| {
                        graph
                            .hyper_clause_facts_of(hyper)
                            .is_some_and(|facts| facts.span() == selection_span)
                    })
                    .map(|hyper| hyper.name().to_owned())
            });
        let Some(name) = name else {
            let awaited = graph
                .checked()
                .protocols()
                .iter()
                .flat_map(|protocol| {
                    let facts = graph.protocol_facts_of(protocol);
                    protocol
                        .awaits()
                        .iter()
                        .enumerate()
                        .map(move |(index, awaited)| (protocol, awaited, facts, index))
                })
                .find(|(_, _, facts, index)| {
                    facts
                        .and_then(|facts| facts.await_span(*index))
                        .is_some_and(|span| span == selection_span)
                });
            if let Some((protocol, awaited, _, _)) = awaited {
                let found = crate::package_inputs::ClockSelection {
                    clause: format!("await {}::{}", protocol.name(), awaited.name()),
                    clock: selection_clock.clone(),
                };
                if !named.contains(&found) {
                    named.push(found);
                }
            }
            continue;
        };
        let found = crate::package_inputs::ClockSelection {
            clause: name,
            clock: selection_clock.clone(),
        };
        if !named.contains(&found) {
            named.push(found);
        }
    }
    Ok(named)
}

#[derive(Clone, Copy)]
enum SourceClockSelections {
    Complete,
    Available,
}

struct AdmittedSourceInputs {
    documents: Vec<FormalSource>,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    libraries: Vec<FormalSource>,
    extension_catalog: fsl_semantics::library::bundle::DefinitionCatalog,
}

impl AdmittedSourceInputs {
    fn read(
        request: &wire::CompileRequest,
        intake: &mut Intake<'_>,
        extension_catalog_override: Option<fsl_semantics::library::bundle::DefinitionCatalog>,
    ) -> Result<Self> {
        let selected_models = request.models.as_deref().unwrap_or_default();
        if selected_models
            .iter()
            .any(|model| !is_model_input_format(model))
        {
            return Err(RunCause::CompleteSelection(CompleteSelection::NativeModels));
        }
        let documents = selected_models
            .iter()
            .enumerate()
            .map(|(index, model)| intake.source(&model.source, &format!("models[{index}].source")))
            .collect::<Result<Vec<_>>>()?;
        let packages = package_input_from_selected_models(intake, selected_models, &documents)?;
        let libraries = library_sources(request, intake)?
            .into_iter()
            .map(|(_, source)| source)
            .collect();
        // Definition reads follow model admission and all library reads.
        let extension_catalog = match extension_catalog_override {
            Some(catalog) => catalog,
            None => extension_catalog(&request.extensions, intake)?,
        };
        Ok(Self {
            documents,
            packages,
            libraries,
            extension_catalog,
        })
    }
}

struct SourceCheckContext {
    parser: std::sync::Arc<fsl_cst::ParserContext>,
    bounds: filament_exact::Bounds,
    storage: filament_exact::StorageBudget,
}

impl SourceCheckContext {
    fn from_intake(intake: &Intake<'_>) -> Self {
        Self {
            parser: std::sync::Arc::clone(&intake.parser),
            bounds: intake.bounds().clone(),
            storage: intake.storage().clone(),
        }
    }
}

/// The pipeline of [`complete_sources`] through S4: the checked unit is
/// handed to `finish` with the admitted domain packages, the library
/// sources and the map from a spine failure to its located cause.
#[allow(
    clippy::too_many_arguments,
    reason = "mirrors the existing wide signature; a parameter struct is a separate refactor"
)]
#[implements("FR-621-AC-31", "FR-640-AC-3")]
fn check_sources<T>(
    request: &wire::CompileRequest,
    request_operand: Option<&str>,
    intake: &mut Intake<'_>,
    sources: &[FormalSource],
    unit_list: bool,
    limits: fsl_replay::spine::SpineLimits,
    integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    extension_catalog_override: Option<fsl_semantics::library::bundle::DefinitionCatalog>,
    clock_selections: SourceClockSelections,
    finish: impl FnOnce(
        &mut Intake<'_>,
        fsl_replay::spine::CheckedUnit,
        &[fsl_replay::spine::TemporalClockSelection],
        fsl_replay::spine::StateClauseExecutionPoints,
        fsl_semantics::model::intake::ModelPackageInput,
        Vec<&FormalSource>,
        Vec<fsl_replay::spine::SuppliedLibrary>,
        Vec<Vec<u8>>,
        Option<
            std::result::Result<
                filament_contract_model::source_obligation::SourceInventoryOutcome,
                crate::package_inputs::InventoryError,
            >,
        >,
        &fsl_semantics::library::bundle::DefinitionCatalog,
        &dyn Fn(fsl_replay::spine::FrontEndFailure) -> RunCause,
    ) -> Result<T>,
) -> Result<T> {
    let admitted = AdmittedSourceInputs::read(request, intake, extension_catalog_override)?;
    let context = SourceCheckContext::from_intake(intake);
    check_admitted_sources(
        request,
        request_operand,
        &context,
        admitted,
        sources,
        unit_list,
        limits,
        integer_division,
        clock_selections,
        |checked,
         clocks,
         points,
         packages,
         libraries,
         library_bytes,
         model_bytes,
         inventory,
         catalog,
         failure| {
            finish(
                intake,
                checked,
                clocks,
                points,
                packages,
                libraries,
                library_bytes,
                model_bytes,
                inventory,
                catalog,
                failure,
            )
        },
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "The existing checker passes its retained native inputs to a scoped owner."
)]
#[implements("FR-621-AC-31", "FR-640-AC-3")]
fn check_admitted_sources<T>(
    request: &wire::CompileRequest,
    request_operand: Option<&str>,
    context: &SourceCheckContext,
    admitted: AdmittedSourceInputs,
    sources: &[FormalSource],
    unit_list: bool,
    limits: fsl_replay::spine::SpineLimits,
    integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    clock_selections: SourceClockSelections,
    finish: impl FnOnce(
        fsl_replay::spine::CheckedUnit,
        &[fsl_replay::spine::TemporalClockSelection],
        fsl_replay::spine::StateClauseExecutionPoints,
        fsl_semantics::model::intake::ModelPackageInput,
        Vec<&FormalSource>,
        Vec<fsl_replay::spine::SuppliedLibrary>,
        Vec<Vec<u8>>,
        Option<
            std::result::Result<
                filament_contract_model::source_obligation::SourceInventoryOutcome,
                crate::package_inputs::InventoryError,
            >,
        >,
        &fsl_semantics::library::bundle::DefinitionCatalog,
        &dyn Fn(fsl_replay::spine::FrontEndFailure) -> RunCause,
    ) -> Result<T>,
) -> Result<T> {
    let AdmittedSourceInputs {
        documents,
        packages,
        libraries,
        extension_catalog,
    } = admitted;
    let libraries: Vec<_> = request
        .libraries
        .as_deref()
        .unwrap_or_default()
        .iter()
        .zip(&libraries)
        .collect();
    if request.handoff.is_some() && unit_list {
        return Err(RunCause::ClauseRequest {
            member: "handoff".to_owned(),
            reason: "requires a single program object".to_owned(),
        });
    }
    let handoff_models = documents
        .iter()
        .map(|document| document.source().text().as_bytes().to_vec())
        .collect();
    let handoff_libraries = libraries
        .iter()
        .map(|(library, read)| fsl_replay::spine::SuppliedLibrary {
            identity: library.identity.clone(),
            source: read.source().identity().clone(),
            path: read.source().path().to_owned(),
            bytes: read.source().text().as_bytes().to_vec(),
        })
        .collect();
    let execution_points = request
        .handoff
        .as_ref()
        .map(decode_handoff_execution_points)
        .transpose()?
        .unwrap_or_default();
    let program_sources = sources.iter().map(FormalSource::source).collect::<Vec<_>>();
    let first_source = program_sources
        .first()
        .copied()
        .ok_or(RunCause::EmptyCompileProgram)?;
    let spine_failure = |refusal: fsl_replay::spine::CompileRefusal| {
        let located = refusal
            .region()
            .and_then(|region| {
                program_sources
                    .iter()
                    .copied()
                    .chain(libraries.iter().map(|(_, read)| read.source()))
                    .find(|candidate| candidate.reference() == region.source())
            })
            .unwrap_or(first_source);
        let failure = Box::new(SpineFailure {
            source: located.identity().clone(),
            path: located.path().to_owned(),
            span: refusal.region().and_then(|region| located.render(region)),
            refusal,
        });
        match request_operand
            .and_then(|operand| extension_missing_member_locus(&failure.refusal, request, operand))
        {
            Some(locus) => RunCause::SpineInputLocus {
                failure,
                locus: Box::new(locus),
            },
            None => RunCause::Spine(failure),
        }
    };
    let dependencies =
        fsl_replay::spine::DependencyInput::new(libraries.iter().map(|(library, read)| {
            fsl_replay::spine::SuppliedLibrary {
                identity: library.identity.clone(),
                source: read.source().identity().clone(),
                path: read.source().path().to_owned(),
                bytes: read.source().text().as_bytes().to_vec(),
            }
        }))
        .and_then(|dependencies| {
            dependencies.with_refinement_internals(libraries.iter().filter_map(|(library, _)| {
                library
                    .refinement_internals
                    .clone()
                    .map(|value| (library.identity.clone(), value))
            }))
        })
        .map_err(|refusal| {
            spine_failure(fsl_replay::spine::CompileRefusal::DependencyInput(refusal))
        })?;
    let parse_requests: Vec<_> = program_sources
        .iter()
        .map(|source| fsl_replay::spine::ParseRequest {
            source: source.identity(),
            path: source.path(),
            bytes: source.text().as_bytes(),
        })
        .collect();
    if unit_list {
        fsl_replay::spine::preflight_unit_list(&parse_requests, &dependencies)
            .map_err(|refusal| spine_failure(*refusal))?;
    }
    let cancel = context.bounds.cancel();
    let bounds = &context.bounds;
    let storage = &context.storage;
    let failure = |failure| match failure {
        fsl_foundation::diagnostic::StageFailure::Cancelled(cause) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(cause)))
        }
        failure => match fsl_replay::spine::refusal_or_fault(failure) {
            Ok(refusal) => spine_failure(*refusal),
            Err(fsl_replay::spine::FrontEndStop::Cancelled(cause)) => {
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(cause)))
            }
            Err(fsl_replay::spine::FrontEndStop::Kernel(stop)) => {
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::KernelStop(stop)))
            }
            Err(fsl_replay::spine::FrontEndStop::Fault(fault)) => {
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(fault)))
            }
        },
    };
    let parsed = parse_requests
        .iter()
        .map(|parse_request| {
            fsl_replay::spine::parse_selecting_extensions_context(
                parse_request,
                fsl_replay::spine::ProfileCatalogInput {
                    catalog: &extension_catalog,
                    limits: fsl_semantics::library::bundle::ResolvedPackageLimits::default(),
                },
                limits.source,
                cancel,
                &context.parser,
            )
            .map(|stage| stage.into_value())
            .map_err(failure)
        })
        .collect::<Result<Vec<_>>>()?;
    let default_clocks = fsl_replay::spine::RequestClocks::default();
    let clocks = request.clocks.as_ref().unwrap_or(&default_clocks);
    let check_selections: Vec<_> = parsed
        .iter()
        .flat_map(|unit| request_check_selections(clocks, unit))
        .collect();
    let mut handoff_inventory = None;
    let (checked, package_selections) = if unit_list {
        let admitted = fsl_replay::spine::admit_parsed_unit_list(parsed, &dependencies)
            .map_err(|refusal| spine_failure(*refusal))?;
        let models = fsl_replay::spine::select_units(
            &admitted,
            &packages,
            limits.model,
            limits.source,
            bounds,
            storage,
        )
        .map_err(failure)?
        .into_value();
        let checked = fsl_replay::spine::check_units(
            &admitted,
            fsl_replay::spine::UnitCheckOptions {
                refinement_internals: request.refinement_internals.as_ref(),
                temporal_selections: &check_selections,
                clocks: Some(clocks),
                check_mode: Some(request.check_mode),
                integer_division,
                ..fsl_replay::spine::UnitCheckOptions::new(
                    package_name(
                        canonical_unit_source(sources)
                            .ok_or(RunCause::EmptyCompileProgram)?
                            .source()
                            .identity(),
                    ),
                    &models,
                    &dependencies,
                    limits,
                    bounds,
                    storage,
                )
            },
        )
        .map_err(failure)?
        .into_value();
        let checked = checked
            .into_iter()
            .next()
            .ok_or(RunCause::EmptyCompileProgram)?;
        let units: Vec<_> = admitted.units().iter().collect();
        let selections = (match clock_selections {
            SourceClockSelections::Complete => request_package_selections,
            SourceClockSelections::Available => request_available_package_selections,
        })(clocks, &checked, &units)
        .map_err(|refusal| spine_failure(*refusal))?;
        (checked, selections)
    } else {
        let parsed = parsed
            .into_iter()
            .next()
            .ok_or(RunCause::EmptyCompileProgram)?;
        let models = fsl_replay::spine::select(&parsed, &packages, limits.model, bounds, storage)
            .map_err(failure)?
            .into_value();
        let checked_result = fsl_replay::spine::check(
            fsl_replay::spine::CheckSubject {
                parsed: &parsed,
                execution_points: Some(&execution_points),
            },
            fsl_replay::spine::UnitCheckOptions {
                refinement_internals: request.refinement_internals.as_ref(),
                temporal_selections: &check_selections,
                clocks: Some(clocks),
                check_mode: Some(request.check_mode),
                integer_division,
                ..fsl_replay::spine::UnitCheckOptions::new(
                    request.handoff.as_ref().map_or_else(
                        || package_name(first_source.identity()),
                        |handoff| handoff.package_name.clone(),
                    ),
                    &models,
                    &dependencies,
                    limits,
                    bounds,
                    storage,
                )
            },
        );
        if request.handoff.is_some() {
            handoff_inventory = Some(
                fsl_replay::source_inventory::fsl_inventory(
                    Some(&parsed),
                    &checked_result,
                    sources[0].identity(),
                )
                .map_err(crate::package_inputs::InventoryError::Refused),
            );
        }
        let checked = checked_result.map_err(failure)?.into_value();
        // An absent `clocks` member selects like an empty one: a clause whose
        // clock needs no configuration still binds its default selection.
        let selections = (match clock_selections {
            SourceClockSelections::Complete => request_package_selections,
            SourceClockSelections::Available => request_available_package_selections,
        })(clocks, &checked, &[&parsed])
        .map_err(|refusal| spine_failure(*refusal))?;
        (checked, selections)
    };
    finish(
        checked,
        &package_selections,
        execution_points,
        packages,
        libraries.iter().map(|(_, source)| *source).collect(),
        handoff_libraries,
        handoff_models,
        handoff_inventory,
        &extension_catalog,
        &failure,
    )
}

/// The request's `libraries`, each with its source read under its caller-named
/// identity (FR-027, ADR-015 D-1). An empty identity refuses as
/// `invalid-request` before any library file is read.
fn library_sources<'r>(
    request: &'r wire::CompileRequest,
    intake: &mut Intake<'_>,
) -> Result<Vec<(&'r wire::Library, FormalSource)>> {
    let libraries = request.libraries.as_deref().unwrap_or_default();
    for library in libraries {
        if library.identity.is_empty() {
            return Err(RunCause::Libraries(LibrarySelection::EmptyIdentity));
        }
    }
    libraries
        .iter()
        .enumerate()
        .map(|(index, library)| {
            Ok((
                library,
                intake.source(&library.source, &format!("libraries[{index}].source"))?,
            ))
        })
        .collect()
}

/// Read the request's extension documents and bind them to a reader-owned
/// definition catalog (FR-660).
fn extension_catalog(
    extensions: &[wire::Extension],
    intake: &mut Intake<'_>,
) -> Result<fsl_semantics::library::bundle::DefinitionCatalog> {
    extension_catalog_using(extensions, |_, file| intake.file(file, intake.remaining))
}

fn extension_catalog_using(
    extensions: &[wire::Extension],
    mut read: impl FnMut(usize, &str) -> Result<Vec<u8>>,
) -> Result<fsl_semantics::library::bundle::DefinitionCatalog> {
    use filament_semantic_value::selection::DefinitionRef;
    use fsl_semantics::library::bundle::{CapabilityId, ExtensionDefinitionSource};

    validate_extension_entries(extensions)?;

    let mut definitions = Vec::with_capacity(extensions.len());
    for (index, extension) in extensions.iter().enumerate() {
        let dependencies = extension
            .depends_on
            .iter()
            .map(|dependency| {
                DefinitionRef::new(dependency.authority.clone(), dependency.identity.clone())
                    .map_err(extension_dependency_cause)
            })
            .collect::<Result<std::collections::BTreeSet<_>>>()?;
        let capabilities = extension
            .capabilities
            .iter()
            .map(|capability| CapabilityId::complete(capability).map_err(extension_catalog_cause))
            .collect::<Result<std::collections::BTreeSet<_>>>()?;
        definitions.push(ExtensionDefinitionSource {
            authority: extension.authority.clone(),
            identity: extension.identity.clone(),
            exact_bytes: read(index, &extension.file)?,
            dependencies,
            capabilities,
        });
    }
    fsl_semantics::library::bundle::DefinitionCatalog::read_extensions(definitions)
        .map_err(extension_catalog_cause)
}

fn extension_dependency_cause(
    error: filament_semantic_value::selection::InvalidDefinitionComponent,
) -> RunCause {
    RunCause::ClauseRequest {
        member: "extensions.depends_on".to_owned(),
        reason: error.to_string(),
    }
}

/// The refusal of an extension catalogue failure: a capability outside the
/// closed inventory is an unknown required feature, every other failure a
/// malformed catalogue.
fn extension_catalog_cause(error: fsl_semantics::library::bundle::PackageError) -> RunCause {
    match error {
        fsl_semantics::library::bundle::PackageError::UnknownCapability(_) => {
            RunCause::UnknownExtensionCapability(error.to_string())
        }
        other => RunCause::ExtensionCatalog(other.to_string()),
    }
}

/// Validate extension labels and logical identity uniqueness before intake
/// reads any program, model, library or extension document.
fn validate_extension_entries(extensions: &[wire::Extension]) -> Result<()> {
    let mut identities = std::collections::BTreeMap::new();
    for (index, extension) in extensions.iter().enumerate() {
        for (member, value) in [
            ("authority", extension.authority.as_str()),
            ("identity", extension.identity.as_str()),
            ("file", extension.file.as_str()),
        ] {
            if value.trim().is_empty() {
                return Err(RunCause::ClauseRequest {
                    member: format!("extensions[{index}].{member}"),
                    reason: "must be a non-blank string".to_owned(),
                });
            }
        }
        let key = (extension.authority.as_str(), extension.identity.as_str());
        if let Some(previous) = identities.insert(key, index) {
            return Err(RunCause::ExtensionCatalog(format!(
                "conflicting-definition: extensions[{previous}] and extensions[{index}] both name {}:{}",
                extension.authority, extension.identity
            )));
        }
        for dependency in &extension.depends_on {
            if dependency.authority.trim().is_empty() || dependency.identity.trim().is_empty() {
                return Err(RunCause::ClauseRequest {
                    member: format!("extensions[{index}].depends_on"),
                    reason: "authority and identity must be non-blank strings".to_owned(),
                });
            }
        }
    }
    Ok(())
}

/// A request selection a complete-V1 (`1-draft`) program does not take.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum CompleteSelection {
    /// The request selects a model source in a native rule-model format.
    NativeModels,
}

impl std::fmt::Display for CompleteSelection {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::NativeModels => "native rule-model sources",
        })
    }
}

/// Why a `1-draft` request's `libraries` refuse (FR-027).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum LibrarySelection {
    /// A library has an empty identity.
    EmptyIdentity,
}

impl std::fmt::Display for LibrarySelection {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("a library has an empty identity")
    }
}

#[implements("FR-287-AC-15")]
fn with_request<T>(
    path: &Path,
    cancel: &filament_exact::Cancel,
    action: impl FnOnce(&Path, &[u8]) -> Result<T>,
) -> std::result::Result<T, Box<RunError>> {
    with_request_limits(
        fsl_replay::Operation::Monitor,
        path,
        REQUEST_BYTES,
        cancel,
        action,
    )
    .map_err(|mut error| {
        if let RunCause::Limit(IntakeLimitKind::RequestBytes { maximum }) = &error.cause {
            error.cause = RunCause::Limit(IntakeLimitKind::FixedRequestBytes { maximum: *maximum });
        }
        error
    })
}

#[implements("FR-287-AC-15")]
fn with_request_limits<T>(
    operation: fsl_replay::Operation,
    path: &Path,
    request_bytes: usize,
    cancel: &filament_exact::Cancel,
    action: impl FnOnce(&Path, &[u8]) -> Result<T>,
) -> std::result::Result<T, Box<RunError>> {
    with_checked_request(operation, path, request_bytes, cancel, |_| Ok(()), action)
}

/// [`with_request_limits`] with an entry's own check of the bytes, run before
/// the shared provision validation.
#[implements("FR-287-AC-15")]
fn with_checked_request<T>(
    operation: fsl_replay::Operation,
    path: &Path,
    request_bytes: usize,
    cancel: &filament_exact::Cancel,
    check: impl FnOnce(&[u8]) -> Result<()>,
    action: impl FnOnce(&Path, &[u8]) -> Result<T>,
) -> std::result::Result<T, Box<RunError>> {
    let bytes = read_request(operation, path, request_bytes, cancel)?;
    check(&bytes)
        .and_then(|()| runtime_sources::validate_bytes(&bytes))
        .and_then(|()| action(path.parent().unwrap_or(Path::new(".")), &bytes))
        .map_err(|cause| RunError::unlocated(operation, cause))
}

#[implements("FR-287-AC-15")]
fn read_request(
    operation: fsl_replay::Operation,
    path: &Path,
    request_bytes: usize,
    cancel: &filament_exact::Cancel,
) -> std::result::Result<Vec<u8>, Box<RunError>> {
    read_file_with_cancel(path, request_bytes, cancel).map_err(|cause| {
        let cause = match cause {
            RunCause::Limit(IntakeLimitKind::FileBytes) => {
                RunCause::Limit(IntakeLimitKind::RequestBytes {
                    maximum: request_bytes,
                })
            }
            cause => cause,
        };
        RunError::unlocated(operation, cause)
    })
}

/// Request settings a caller supplies beside the request file rather than
/// inside it. Each request member is read exactly as its in-file counterpart
/// would be (FR-640); `limits` configures run and compile stages (FR-869,
/// FR-961).
#[derive(Clone, Copy, Debug, Default)]
pub struct RequestOverrides<'a> {
    /// The `clocks` object, as the driver's `--clocks` file carries it. A request
    /// that also carries `clocks` is refused `invalid-request` at stage `request`.
    pub clocks: Option<&'a serde_json::value::RawValue>,
    /// The file the checked package is written to, as the driver's `--output`
    /// names it (FR-810). Only a compile reads it; a request that also carries
    /// `output` is refused `invalid-request` at stage `request`.
    pub output: Option<&'a Path>,
    /// The stage, value and observation settings the caller names (FR-312,
    /// FR-869, FR-961), each with its value. A named setting replaces the
    /// published default and the request's value, also when it equals the
    /// default; a setting not named keeps the request's. A run that compiles
    /// refuses an observation setting given beside `clause.observation_limits`.
    pub limits: Option<&'a std::collections::BTreeMap<fsl_foundation::Setting, u64>>,
}

impl RequestOverrides<'_> {
    fn deadline_ms(&self) -> u64 {
        self.limits
            .and_then(|limits| limits.get(&fsl_foundation::Setting::EvaluationDeadlineMs))
            .copied()
            .unwrap_or(analyze::deadline::DEFAULT_DEADLINE_MS)
    }
    /// The published stage limits with each stage setting the caller names.
    fn spine_limits(&self) -> fsl_replay::spine::SpineLimits {
        let mut limits = fsl_replay::spine::SpineLimits::default();
        for (setting, bound) in self.limits.into_iter().flatten() {
            fsl_foundation::SettingLimits::set_bound(&mut limits, *setting, *bound);
        }
        limits
    }

    /// `value` with each caller-named value setting replaced.
    pub(super) fn value_limits_over(
        &self,
        mut value: filament_exact::ValueLimits,
    ) -> filament_exact::ValueLimits {
        for (setting, bound) in self.limits.into_iter().flatten() {
            if fsl_foundation::VALUE_SETTINGS.contains(setting) {
                if let Some(field) = fsl_foundation::value_limit_field(&mut value, *setting) {
                    *field = *bound;
                }
            }
        }
        value
    }

    /// Only a target-tool run takes these settings, after route admission.
    #[implements("FR-255-AC-59")]
    fn evidence_limits(&self) -> fsl_replay::spine::EvidenceLimits {
        let mut limits = fsl_replay::spine::EvidenceLimits::default();
        for (setting, bound) in self.limits.into_iter().flatten() {
            fsl_foundation::SettingLimits::set_bound(&mut limits, *setting, *bound);
        }
        limits
    }

    /// The published observation limits with each setting the caller names, or
    /// `None` when the caller names no observation setting.
    fn observation_limits(&self) -> Option<fsl_semantics::model::observation::ObservationLimits> {
        let mut limits = fsl_semantics::model::observation::ObservationLimits::default();
        let mut named = false;
        for (setting, bound) in self.limits.into_iter().flatten() {
            named |= fsl_foundation::SettingLimits::set_bound(&mut limits, *setting, *bound);
        }
        named.then_some(limits)
    }

    /// The caller's population-binding limits for a call snapshot.
    fn population_admission_limits(
        &self,
    ) -> fsl_semantics::model::population::PopulationAdmissionLimits {
        let mut limits = fsl_semantics::model::population::PopulationAdmissionLimits::default();
        for (setting, bound) in self.limits.into_iter().flatten() {
            fsl_foundation::SettingLimits::set_bound(&mut limits, *setting, *bound);
        }
        limits
    }
}

#[implements("FR-640-AC-14")]
fn request_with_overrides<T: wire::ClocksRequest>(
    bytes: &[u8],
    overrides: &RequestOverrides<'_>,
) -> Result<T> {
    let mut request: T = request(bytes)?;
    if let Some(supplied) = overrides.clocks {
        let Object(envelope): Object<wire::Envelope<'_>> = serde_json::from_slice(bytes)?;
        let members: std::collections::BTreeMap<String, &serde_json::value::RawValue> =
            serde_json::from_str(envelope.request.get())?;
        if members.contains_key("clocks") {
            return Err(RunCause::ClocksGivenTwice);
        }
        *request.clocks_mut() = wire::read_clocks(supplied)?;
    }
    Ok(request)
}

fn request<T: wire::RequestKind>(bytes: &[u8]) -> Result<T> {
    request_with_format(bytes, T::FORMAT)
}

fn request_with_format<T: wire::RequestKind>(bytes: &[u8], format: WireFormat) -> Result<T> {
    let Object(envelope): Object<wire::Envelope<'_>> = serde_json::from_slice(bytes)?;
    if envelope.format != format.as_str() {
        return Err(request_shape::not_read(format, &envelope.format));
    }
    let Object(request): Object<T> = serde_json::from_str(envelope.request.get())?;
    request.validate()?;
    Ok(request)
}

fn check_file_count(counts: FileCounts) -> Result<()> {
    let mut remaining_files = FILES;
    for (category, requested) in [
        (FileCategory::Program, counts.programs),
        (FileCategory::Model, counts.models),
        (FileCategory::Observation, counts.observations),
        (FileCategory::Extension, counts.extensions),
    ] {
        remaining_files = remaining_files
            .checked_sub(requested)
            .ok_or(RunCause::Limit(IntakeLimitKind::SelectedFiles {
                category,
                requested,
                remaining: remaining_files,
                maximum: FILES,
            }))?;
    }
    Ok(())
}

fn intake(directory: &Path, counts: FileCounts) -> Result<Intake<'_>> {
    intake_with_limit(directory, counts, DEPENDENT_BYTES, None, None)
}

fn intake_with_bytes(directory: &Path, counts: FileCounts, maximum: usize) -> Result<Intake<'_>> {
    intake_with_limit(
        directory,
        counts,
        maximum,
        Some(DependentLimit::CallerConfigured),
        None,
    )
}

/// An intake over `directory`, using the active route's execution resources
/// when supplied.
fn intake_with_limit<'directory>(
    directory: &'directory Path,
    counts: FileCounts,
    maximum: usize,
    dependent_limit: Option<DependentLimit>,
    route: Option<&fsl_foundation::exec::Exec<'_>>,
) -> Result<Intake<'directory>> {
    check_file_count(counts)?;
    let additional_files =
        FILES - counts.programs - counts.models - counts.observations - counts.extensions;
    let (bounds, storage) = route.map_or_else(
        || {
            let bounds = fsl_replay_spine::route::route_bounds(
                fsl_replay_base::limits::default_value_limits(),
                &filament_exact::Cancel::new(),
            );
            let storage = fsl_replay_spine::route::route_exec(&bounds)
                .storage()
                .clone();
            (bounds, storage)
        },
        |route| (route.bounds().clone(), route.storage().clone()),
    );
    Ok(Intake {
        cancel: bounds.cancel().clone(),
        bounds,
        storage,
        parser: std::sync::Arc::new(fsl_cst::ParserContext::new()),
        additional_files,
        directory,
        remaining: maximum,
        maximum,
        dependent_limit,
        capture: None,
        prefetched_observations: std::collections::BTreeMap::new(),
        sources: Vec::new(),
    })
}

/// Read the typed selection before provider setup or dependent file intake.
/// A lone missing run group is deferred here by FR-1047 shape admission.
#[implements("FR-296-AC-8", "FR-1047-AC-10", "FR-296-AC-10")]
#[implements("FR-1047-AC-13", "FR-1047-AC-14")]
fn read_run_selection(
    bytes: &[u8],
    overrides: &RequestOverrides<'_>,
    backend: fsl_replay::ExecutionBackendChoice,
) -> Result<(wire::Request, fsl_eval::execution::PrepareLimits)> {
    if let Some(member) =
        relationships::duplicate_selection_member(bytes).map_err(RunCause::Json)?
    {
        return Err(RunCause::ClauseRequest {
            member,
            reason: "member is repeated".to_owned(),
        });
    }
    let request: wire::Request = request_with_overrides(bytes, overrides)?;
    if request.evidence.is_some() && request.model_based_test.is_none() {
        return Err(RunCause::ClauseRequest {
            member: "evidence".to_owned(),
            reason: "requires a model-based test".to_owned(),
        });
    }
    // FR-255 Behavior 16: the run member and the source or package form decide
    // which overrides apply; a request with no run member refuses below.
    if let Some(route) = selected_route(&request) {
        overrides::admit(route, overrides)?;
    }
    let prepare = overrides::prepare_limits(overrides, backend)?;
    if request.package.is_none() && request.refinement_internals.is_some() {
        return Err(RunCause::ClauseRequest {
            member: "refinement_internals".to_owned(),
            reason: "requires a selected package".to_owned(),
        });
    }
    // FR-1031: the first refusal in table order is the selection conflict.
    refuse_transfer_selection_conflict(&request)?;
    // FR-1052: a `require_certified` that is not a boolean refuses before any
    // selected file is opened.
    analyze::read_certification(request.require_certified.clone())?;
    // FR-1045: reject malformed correlation selection before any selected
    // program, package, model or snapshot file is opened.
    relationships::validate_request(request.call.as_ref())?;
    if selects_no_run_member(&request) {
        // Preserve the package's own selection conflicts and the source's
        // law, file-count and identity errors ahead of the missing group.
        if request.package.is_some() {
            package_run::validate_request(&request)?;
        } else {
            let source = read_source_selection(&request)?;
            check_file_count(run_file_counts(&request))?;
            source.program.source.identity.bind("program.source")?;
        }
        return Err(request_shape::no_run_member());
    }
    Ok((request, prepare))
}

struct SourceSelection<'a> {
    program: &'a wire::Program,
    integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    library_integer_division: Vec<(String, fsl_replay::AdmittedIntegerDivision)>,
}

#[implements("FR-1047-AC-10", "FR-1047-AC-14")]
fn read_source_selection(request: &wire::Request) -> Result<SourceSelection<'_>> {
    let program = required_program(request)?;
    let integer_division =
        read_integer_division(request.integer_division.as_ref(), "integer_division")?;
    let library_integer_division = request
        .libraries
        .iter()
        .enumerate()
        .map(|(index, library)| {
            read_integer_division(
                library.integer_division.as_ref(),
                &format!("libraries[{index}].integer_division"),
            )
            .map(|law| law.map(|law| (library.identity.clone(), law)))
        })
        .collect::<Result<Vec<_>>>()?
        .into_iter()
        .flatten()
        .collect::<Vec<_>>();
    validate_extension_entries(&request.extensions)?;
    Ok(SourceSelection {
        program,
        integer_division,
        library_integer_division,
    })
}

#[implements("FR-1047-AC-14")]
fn run_file_counts(request: &wire::Request) -> FileCounts {
    FileCounts {
        // A library source is a program source a `1-draft` program
        // imports, and counts toward the same file limits (FR-100,
        // mirroring FR-027).
        programs: request.libraries.len().saturating_add(1),
        models: request.models.len(),
        observations: request.clause.as_ref().map_or(0, |clause| {
            clause
                .observations
                .values()
                .collect::<std::collections::BTreeSet<_>>()
                .len()
        }) + usize::from(
            request
                .call
                .as_ref()
                .is_some_and(|call| call.snapshot.is_some()),
        ) + usize::from(
            request
                .model_based_test
                .as_ref()
                .and_then(|member| member.get("initial"))
                .and_then(serde_json::Value::as_str)
                .is_some(),
        ),
        extensions: request.extensions.len(),
    }
}

#[implements("FR-296-AC-10")]
fn prepare_run_bytes_with_sources(
    directory: &Path,
    bytes: &[u8],
    dependent_bytes: usize,
    overrides: &RequestOverrides<'_>,
    admitted_sources: &mut crate::Sources,
    cache: Option<&package_run::AdmissionCache>,
    backend: fsl_replay::ExecutionBackendChoice,
    cancel: &filament_exact::Cancel,
) -> Result<PreparedRun> {
    poll_cancel(cancel)?;
    let (request, prepare) = read_run_selection(bytes, overrides, backend)?;
    // FR-100, FR-1039: a selected checked package runs from its own records,
    // refusing every member that would restate them before any file is read.
    if let Some(package) = &request.package {
        let prepared = package_run::prepare(
            directory,
            &request,
            package,
            dependent_bytes,
            overrides,
            cache,
            cancel,
        );
        poll_cancel(cancel)?;
        if let Ok(prepared) = &prepared {
            *admitted_sources = prepared.sources();
        }
        return prepared.map(|prepared| PreparedRun::Package(Box::new(prepared)));
    }
    let SourceSelection {
        program,
        integer_division,
        library_integer_division,
    } = read_source_selection(&request)?;
    // FR-931: a malformed `tl_lowering` member refuses before any source
    // file is read.
    if let Some(member) = &request.tl_lowering {
        tl::decode(member)?;
    }
    if let Some(member) = &request.model_based_test {
        let bounds =
            fsl_replay_spine::route::route_bounds(overrides::item_limits(overrides).value, cancel);
        let ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        model_based_test::decode(member, ctx.bounds(), ctx.builder()).map_err(
            |error| match error {
                model_based_test::DecodeError::Request(cause) => cause,
                model_based_test::DecodeError::Stop(stop) => ctx_stop(&ctx, stop),
            },
        )?;
        overrides::refuse_request_clocks(overrides::RunRoute::ModelBasedTest, &request.clocks)?;
    }
    if request.tl_lowering.is_some() && request.model_based_test.is_some() {
        return Err(RunCause::ClauseRequest {
            member: "model_based_test".to_owned(),
            reason: "model_based_test and tl_lowering are mutually exclusive".to_owned(),
        });
    }
    if let Some(transfer) = &request.refinement_transfer {
        validate_transfer_member(&request, transfer)?;
        let observation = transfer
            .observation_limits
            .as_ref()
            .map(|stated| fsl_replay::spine::ObservationLimitsWire::resolve(Some(stated)))
            .transpose()
            .map_err(|error| RunCause::ClauseRequest {
                member: error.at,
                reason: error.reason,
            })?;
        let effective = overrides::effective_limits(
            overrides::RunRoute::RefinementTransfer,
            overrides::RequestLimits {
                observation,
                ..Default::default()
            },
            overrides,
        )?;
        let mut intake = intake_with_bytes(
            directory,
            FileCounts {
                programs: request.libraries.len().saturating_add(1),
                models: request.models.len(),
                observations: transfer
                    .observations
                    .values()
                    .collect::<std::collections::BTreeSet<_>>()
                    .len(),
                extensions: request.extensions.len(),
            },
            dependent_bytes,
        )?
        .with_cancel(cancel);
        let source = intake.source(&program.source, "program.source")?;
        require_native_header(source.source())?;
        return Ok(PreparedRun::RefinementTransfer(Box::new(
            transfer::PreparedTransfer {
                directory: directory.to_path_buf(),
                dependent_bytes,
                request,
                source,
                integer_division,
                limits: Box::new(effective),
            },
        )));
    }
    if request.items.is_some() {
        return Err(RunCause::ClauseRequest {
            member: "items".to_owned(),
            reason: "items is handled by the multi-selection runner".to_owned(),
        });
    }
    if request.verification_plan.is_some() {
        return Err(RunCause::ClauseRequest {
            member: "verification_plan".to_owned(),
            reason: "a verification plan is run by the plan coordinator route".to_owned(),
        });
    }
    let mut intake = intake_with_bytes(directory, run_file_counts(&request), dependent_bytes)?
        .with_cancel(cancel);
    let prepared = (|| {
        reject_current_parameters_before_sources(&mut intake, request.clause.as_ref())?;
        // The program source is read exactly once; its declared edition decides
        // the runner before any model or library source is read (FR-100).
        let source = intake.source(&program.source, "program.source")?;
        require_native_header(source.source())?;
        prepare_complete_run(
            &mut intake,
            &request,
            source,
            integer_division,
            library_integer_division,
            overrides,
            prepare,
        )
    })();
    *admitted_sources = crate::Sources::from_sources(intake.sources.iter().cloned());
    prepared
}

type SelectionPresence = fn(&wire::Request) -> bool;

/// The request members FR-1031's first row names beside `export`, in the
/// order a refusal lists them, each with its presence in a typed request.
const TRANSFER_EXCLUSIVE: [(&str, SelectionPresence); 9] = [
    ("package", |request| request.package.is_some()),
    ("call", |request| request.call.is_some()),
    ("clause", |request| request.clause.is_some()),
    ("items", |request| request.items.is_some()),
    ("tl_lowering", |request| request.tl_lowering.is_some()),
    ("model_based_test", |request| {
        request.model_based_test.is_some()
    }),
    ("verification_plan", |request| {
        request.verification_plan.is_some()
    }),
    ("synthesis", |request| request.synthesis.is_some()),
    ("export_evidence", |request| {
        request.export_evidence.is_some()
    }),
];

/// FR-1031's first row: `refinement_transfer` beside any other selection
/// member refuses at `request`, naming every selection member present.
fn refuse_transfer_selection_conflict(request: &wire::Request) -> Result<()> {
    if request.refinement_transfer.is_none() {
        return Ok(());
    }
    let present: Vec<_> = TRANSFER_EXCLUSIVE
        .into_iter()
        .filter_map(|(name, is_present)| is_present(request).then_some(name))
        .collect();
    if present.is_empty() {
        return Ok(());
    }
    Err(transfer_conflict(&present))
}

/// The refusal of `refinement_transfer` beside the selection members
/// `present`.
fn transfer_conflict(present: &[&str]) -> RunCause {
    RunCause::ClauseRequest {
        member: "refinement_transfer".to_owned(),
        reason: format!(
            "refinement_transfer is exclusive with {}",
            present.join(", ")
        ),
    }
}

fn validate_transfer_member(
    request: &wire::Request,
    member: &wire::RefinementTransfer,
) -> Result<()> {
    if member.refinement.is_empty() {
        return Err(RunCause::ClauseRequest {
            member: "/refinement_transfer/refinement".to_owned(),
            reason: "expected a non-empty refinement name".to_owned(),
        });
    }
    if member.clauses.is_empty() {
        return Err(RunCause::ClauseRequest {
            member: "/refinement_transfer/clauses".to_owned(),
            reason: "expected a non-empty clause list".to_owned(),
        });
    }
    let mut clauses = std::collections::BTreeSet::new();
    for (index, clause) in member.clauses.iter().enumerate() {
        if clause.is_empty() {
            return Err(RunCause::ClauseRequest {
                member: format!("/refinement_transfer/clauses/{index}"),
                reason: "expected a non-empty clause name".to_owned(),
            });
        }
        if !clauses.insert(clause) {
            return Err(RunCause::ClauseRequest {
                member: format!("/refinement_transfer/clauses/{index}"),
                reason: "a clause name occurs more than once".to_owned(),
            });
        }
    }
    for (side, subject) in [
        ("abstract", &member.abstract_subject),
        ("concrete", &member.concrete),
    ] {
        if subject.model.is_empty() {
            return Err(RunCause::ClauseRequest {
                member: format!("/refinement_transfer/{side}/model"),
                reason: "expected a non-empty model alias".to_owned(),
            });
        }
        if subject.initial.is_empty() {
            return Err(RunCause::ClauseRequest {
                member: format!("/refinement_transfer/{side}/initial"),
                reason: "expected a non-empty initial snapshot list".to_owned(),
            });
        }
        for (index, initial) in subject.initial.iter().enumerate() {
            if initial.is_empty() {
                return Err(RunCause::ClauseRequest {
                    member: format!("/refinement_transfer/{side}/initial/{index}"),
                    reason: "expected a non-empty snapshot key".to_owned(),
                });
            }
            if !member.observations.contains_key(initial) {
                return Err(RunCause::ClauseRequest {
                    member: format!("/refinement_transfer/{side}/initial/{index}"),
                    reason: "initial snapshot key is absent from observations".to_owned(),
                });
            }
        }
    }
    if let Some(premises) = &member.premises {
        for name in premises.claims.keys() {
            if !member.clauses.contains(name) {
                return Err(RunCause::ClauseRequest {
                    member: format!("/refinement_transfer/premises/claims/{name}"),
                    reason: "premise clause is absent from clauses".to_owned(),
                });
            }
        }
    }
    if request
        .models
        .iter()
        .any(|model| !is_model_input_format(model))
    {
        return Err(RunCause::CompleteRunSelection(
            CompleteRunSelection::NativeModel,
        ));
    }
    Ok(())
}

/// The route of a `native-run/1` request's run member over its source or
/// package form, or `None` when it names no run member.
fn selected_route(request: &wire::Request) -> Option<overrides::RunRoute> {
    use overrides::RunRoute;
    let package = request.package.is_some();
    let form = |source, packaged| if package { packaged } else { source };
    if request.model_based_test.is_some() {
        Some(RunRoute::ModelBasedTest)
    } else if request.refinement_transfer.is_some() {
        Some(RunRoute::RefinementTransfer)
    } else if request.tl_lowering.is_some() {
        Some(form(RunRoute::TlLowering, RunRoute::PackageTlLowering))
    } else if request.clause.is_some() {
        Some(form(RunRoute::Clause, RunRoute::PackageClause))
    } else if request.call.is_some() {
        Some(form(RunRoute::Call, RunRoute::PackageCall))
    } else {
        None
    }
}

/// FR-931: prepare a `tl_lowering` request. Its clause is read through
/// FR-312's clause-run reader as a `temporal` selection over the trace to
/// cross-evaluate (or an empty one), so the compile, the trace's admission
/// and every refusal before evaluation are the clause run's own.
fn prepare_lowering(
    intake: &mut Intake<'_>,
    request: &wire::Request,
    member: &serde_json::Value,
    source: FormalSource,
    stage_limits: SpineLimits,
    observation_override: Option<fsl_semantics::model::observation::ObservationLimits>,
    overrides: &RequestOverrides<'_>,
) -> Result<PreparedRun> {
    if request.call.is_some() || request.clause.is_some() {
        return Err(RunCause::ClauseRequest {
            member: "tl_lowering".to_owned(),
            reason: "tl_lowering, call and clause are mutually exclusive".to_owned(),
        });
    }
    let lowering = tl::decode(member)?;
    let mut clause: wire::ClauseRun = serde_json::from_value(tl::selection(&lowering))?;
    let text = source.source().text().to_owned();
    let value_limits = overrides.value_limits_over(fsl_replay_base::limits::default_value_limits());
    let run = clause::read(
        intake,
        request,
        &clause,
        source,
        stage_limits,
        value_limits,
        observation_override,
    )?;
    let behaviours = match &lowering.cross {
        Some(tl::CrossEvaluate::Initial { max_steps, .. }) => {
            Some(initial_subject(&run.snapshots, *max_steps)?)
        }
        Some(tl::CrossEvaluate::Trace { .. }) | None => None,
    };
    let sources = crate::Sources::from_sources(intake.sources.iter().cloned());
    Ok(PreparedRun::TlLowering(Box::new(PreparedLowering {
        deadline: None,
        request: run,
        lowering,
        behaviours,
        source: text,
        sources,
        emit_output_bytes: fsl_package_base::internal::emit_limit_values(
            &overrides::item_limits(overrides).subject.emit,
        )
        .0,
    })))
}

/// FR-931 `cross_evaluate.initial`: the snapshot the lowering's model
/// subject is built from, and the longest behaviour. A universe is a
/// complete population, so a population the snapshot marks incomplete
/// refuses `incomplete_population` naming it, as FR-620 refuses a universe
/// snapshot's.
fn initial_subject(
    provision: &fsl_semantics::model::observation::DocumentProvision,
    max_steps: u64,
) -> Result<(fsl_semantics::model::observation::DocumentRef, usize)> {
    let mut snapshots = provision.keys();
    let (Some(initial), None) = (snapshots.next(), snapshots.next()) else {
        return Err(RunCause::ClauseRequest {
            member: "tl_lowering.cross_evaluate.initial".to_owned(),
            reason: "expected one snapshot file".to_owned(),
        });
    };
    let reference =
        serde_json::json!({"authority": initial.authority, "identity": initial.identity});
    let subject: fsl_analyze::analyze::document::SubjectSelection =
        serde_json::from_value(serde_json::json!({
            "initial_states": [reference],
            "universes": [reference],
            "proof_bounds": [],
        }))?;
    subject
        .check_universes(provision)
        .map_err(RunCause::AnalyzeUniverse)?;
    let max_steps = usize::try_from(max_steps).map_err(|_| RunCause::ClauseRequest {
        member: "tl_lowering.cross_evaluate.max_steps".to_owned(),
        reason: "the step bound does not fit this platform".to_owned(),
    })?;
    Ok((initial.clone(), max_steps))
}

/// Prepare FR-100's function or clause selection without executing a stage.
/// `source` is the program source, already read by bounded intake.
#[ix_trace_rs::string_edge]
fn read_integer_division(
    value: Option<&serde_json::Value>,
    member: &str,
) -> Result<Option<fsl_replay::AdmittedIntegerDivision>> {
    let Some(value) = value else {
        return Ok(None);
    };
    let law = value.as_str().ok_or_else(|| RunCause::ClauseRequest {
        member: member.to_owned(),
        reason: "expected one of euclidean, floor and truncating".to_owned(),
    })?;
    let role = match law {
        "euclidean" => fsl_replay::DefinitionRole::IntegerDivisionEuclidean,
        "floor" => fsl_replay::DefinitionRole::IntegerDivisionFloor,
        "truncating" => fsl_replay::DefinitionRole::IntegerDivisionTruncating,
        _ => {
            return Err(RunCause::IntegerDivisionLaw {
                member: member.to_owned(),
                value: law.to_owned(),
            });
        }
    };
    fsl_replay::admit_integer_division(&[role.reference()], None)
        .map(Some)
        .map_err(|_| RunCause::ClauseRequest {
            member: member.to_owned(),
            reason: "the selected law could not be admitted".to_owned(),
        })
}

#[implements("FR-960-AC-3", "FR-1052-AC-17", "FR-296-AC-10")]
fn prepare_complete_run(
    intake: &mut Intake<'_>,
    request: &wire::Request,
    source: FormalSource,
    integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    library_integer_division: Vec<(String, fsl_replay::AdmittedIntegerDivision)>,
    overrides: &RequestOverrides<'_>,
    prepare: fsl_eval::execution::PrepareLimits,
) -> Result<PreparedRun> {
    let stage_limits = overrides.spine_limits();
    let observation_override = overrides.observation_limits();
    if let Some(member) = &request.tl_lowering {
        return prepare_lowering(
            intake,
            request,
            member,
            source,
            stage_limits,
            observation_override,
            overrides,
        );
    }
    if let Some(member) = &request.model_based_test {
        return model_based_test::prepare(
            intake,
            request,
            member,
            model_based_test::Context {
                source,
                integer_division,
                library_integer_division,
                overrides,
            },
        );
    }
    if let Some(clause) = &request.clause {
        if request.call.is_some() {
            return Err(RunCause::ClauseRequest {
                member: "call".to_owned(),
                reason: "call and clause are mutually exclusive".to_owned(),
            });
        }
        let value_limits = clause_value_limits(clause, overrides)?;
        let request = clause::read(
            intake,
            request,
            clause,
            source,
            stage_limits,
            value_limits,
            observation_override,
        )?;
        let sources = crate::Sources::from_sources(intake.sources.iter().cloned());
        return Ok(PreparedRun::Clause(Box::new(PreparedClauseRun {
            deadline: None,
            emit_output_bytes: fsl_package_base::internal::emit_limit_values(
                &overrides::item_limits(overrides).subject.emit,
            )
            .0,
            request: Box::new(request),
            sources,
        })));
    }
    if request
        .models
        .iter()
        .any(|model| !is_model_input_format(model))
    {
        return Err(RunCause::CompleteRunSelection(
            CompleteRunSelection::NativeModel,
        ));
    }
    let Some(call) = &request.call else {
        return Err(RunCause::CompleteRunSelection(CompleteRunSelection::NoCall));
    };
    // FR-960: a malformed `requirements` refuses before any model,
    // library or compile is read.
    let requirements = call
        .requirements
        .as_ref()
        .map(|value| requirements::read(value, "/call/requirements"))
        .transpose()?;
    let documents = request
        .models
        .iter()
        .enumerate()
        .map(|(index, model)| intake.source(&model.source, &format!("models[{index}].source")))
        .collect::<Result<Vec<_>>>()?;
    let packages = package_input_from_selected_models(intake, &request.models, &documents)?;
    let libraries = request
        .libraries
        .iter()
        .enumerate()
        .map(|(index, library)| {
            Ok((
                library,
                intake.source(&library.source, &format!("libraries[{index}].source"))?,
            ))
        })
        .collect::<Result<Vec<(&wire::RunLibrary, FormalSource)>>>()?;
    // FR-660: the same request-owned catalog is available to run compilation.
    let extension_catalog = extension_catalog(&request.extensions, intake)?;
    let dependencies =
        fsl_replay::spine::DependencyInput::new(libraries.iter().map(|(library, read)| {
            fsl_replay::spine::SuppliedLibrary {
                identity: library.identity.clone(),
                source: read.source().identity().clone(),
                path: read.source().path().to_owned(),
                bytes: read.source().text().as_bytes().to_vec(),
            }
        }))
        .and_then(|dependencies| {
            dependencies.with_refinement_internals(libraries.iter().filter_map(|(library, _)| {
                library
                    .refinement_internals
                    .as_ref()
                    .map(|value| (library.identity.clone(), value.clone()))
            }))
        })
        .and_then(|dependencies| dependencies.with_integer_division(library_integer_division))
        .map_err(|refusal| {
            spine_run_failure(
                &source,
                libraries.iter().map(|(_, source)| source),
                fsl_replay::spine::CompileRefusal::DependencyInput(refusal),
            )
        })?;
    let relationship_navigation = if let Some(selection) = call.relationships.as_ref() {
        let parse_request = fsl_replay::spine::ParseRequest {
            source: source.source().identity(),
            path: source.source().path(),
            bytes: source.source().text().as_bytes(),
        };
        let cancel = intake.cancel.clone();
        let parsed = fsl_replay::spine::parse_selecting_extensions_context(
            &parse_request,
            fsl_replay::spine::ProfileCatalogInput {
                catalog: &extension_catalog,
                limits: fsl_semantics::library::bundle::ResolvedPackageLimits::default(),
            },
            stage_limits.source,
            &cancel,
            intake.parser_context(),
        )
        .map(|stage| stage.into_value())
        .map_err(|failure| match failure {
            fsl_foundation::diagnostic::StageFailure::Cancelled(cause) => {
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(cause)))
            }
            failure => match fsl_replay::spine::refusal_or_fault(failure) {
                Ok(refusal) => spine_run_failure(
                    &source,
                    libraries.iter().map(|(_, source)| source),
                    *refusal,
                ),
                Err(fsl_replay::spine::FrontEndStop::Cancelled(cause)) => {
                    RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(cause)))
                }
                Err(fsl_replay::spine::FrontEndStop::Kernel(stop)) => {
                    RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::KernelStop(stop)))
                }
                Err(fsl_replay::spine::FrontEndStop::Fault(fault)) => {
                    RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(fault)))
                }
            },
        })?;
        Some(relationships::validate_package_mappings(
            selection,
            parsed
                .unit()
                .selections()
                .models
                .iter()
                .map(|model| model.identity.clone()),
            &packages,
            intake,
        )?)
    } else {
        None
    };
    let mut spine_call = read_call(call, request, overrides)?;
    if let Some(file) = &call.snapshot {
        let limits = observation_override.unwrap_or_default();
        let bytes = intake.file(file, intake.remaining)?;
        let (snapshot_bytes, relationship_extents) =
            relationships::snapshot_document(&bytes, call.relationships.as_ref())?;
        let observation =
            fsl_replay::spine::SuppliedObservation::from_document("snapshot", snapshot_bytes)
                .map_err(|error| RunCause::ClauseRequest {
                    member: error.at,
                    reason: error.reason,
                })?;
        spine_call.snapshot = Some(fsl_replay::spine::CallSnapshot {
            observation,
            limits,
            admission_limits: overrides.population_admission_limits(),
            relationship_selection: call.relationships.clone(),
            relationship_extents,
            relationship_navigation,
        });
    }
    spine_call.clocks = request.clocks.clone();
    Ok(PreparedRun::Function(PreparedFunctionRun {
        data: Box::new(FunctionRunData {
            prepare,
            source,
            models: documents,
            libraries: libraries.into_iter().map(|(_, source)| source).collect(),
            packages,
            dependencies,
            extension_catalog,
            limits: stage_limits,
            call: spine_call,
            emit_output_bytes: overrides::stated_emit(overrides).unwrap_or_else(|| {
                fsl_replay::spine::PackageEmissionLimits::default().output_bytes
            }),
            integer_division,
            requirements,
            certification_override: analyze::read_certification_override(
                request.require_certified.clone(),
            )?,
            item_limits: overrides::item_limits(overrides),
        }),
    }))
}

/// A prepared FR-931 lowering: the valuation run of its clause and what the
/// record is built from.
pub struct PreparedLowering {
    deadline: Option<analyze::deadline::PreparedDeadline>,
    request: fsl_replay::spine::ClauseRunRequest,
    lowering: tl::TlLowering,
    /// `cross_evaluate.initial`'s snapshot and longest behaviour.
    behaviours: Option<(fsl_semantics::model::observation::DocumentRef, usize)>,
    source: String,
    sources: crate::Sources,
    emit_output_bytes: u64,
}

/// Execute a prepared FR-931 TL lowering and retain the standard run error
/// envelope used by the command API.
///
/// Request and dependent-file limits are enforced while constructing the
/// `PreparedLowering` through [`prepare_run`].
/// value.
#[implements("FR-287-AC-15")]
pub fn execute_tl_lowering(
    mut prepared: PreparedLowering,
) -> std::result::Result<RunResult, Box<RunError>> {
    let sources = prepared.sources.clone();
    let deadline = prepared.deadline.take().expect("the split route owns its intake deadline");
    deadline.run(|deadline| {
        poll_cancel(deadline.cancel())?;
        publish_run_result(execute_lowering(prepared, deadline.cancel()), deadline)
    })
    .map_err(|cause| {
        Box::new(RunError::new(
            fsl_replay::Operation::Execute,
            cause,
            sources,
        ))
    })
}

/// Execute a prepared FR-1039 package call and retain the standard run error
/// envelope used by the command API.
///
/// Request and dependent-file limits are enforced while constructing the
/// `PreparedPackageRun` through [`prepare_run`].
/// package.
#[implements("FR-287-AC-15")]
pub fn execute_package_run(
    prepared: PreparedPackageRun,
) -> std::result::Result<RunResult, Box<RunError>> {
    let sources = prepared.sources();
    let operation = prepared.operation();
    package_run::execute(prepared)
        .map_err(|cause| Box::new(RunError::new(operation, cause, sources)))
}

#[implements("FR-931-AC-15")]
fn execute_lowering(
    prepared: PreparedLowering,
    cancel: &filament_exact::Cancel,
) -> Result<RunResult> {
    let PreparedLowering {
        request,
        lowering,
        behaviours,
        source,
        sources,
        emit_output_bytes,
        ..
    } = prepared;
    let accounting = request.accounting;
    let bounds = fsl_replay_spine::route::route_bounds(accounting, cancel);
    let mut exec =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let (report, selection) = match &behaviours {
        Some((initial, max_steps)) => {
            fsl_replay::spine::run_temporal_behaviours_with_cancel_and_selection(
                request, initial, *max_steps, cancel,
            )
        }
        None => {
            fsl_replay::spine::run_temporal_valuation_with_cancel_and_selection(request, cancel)
        }
    }
    .map_err(|error| RunCause::ClauseRequest {
        member: "tl_lowering".to_owned(),
        reason: error.to_string(),
    })?;
    poll_cancel(cancel)?;
    let valuation = match &report.disposition {
        fsl_replay::spine::ClauseDisposition::TemporalValuation(valuation) => valuation,
        fsl_replay::spine::ClauseDisposition::MissingName { name } => {
            return Err(RunCause::TlClause { name: name.clone() });
        }
        // FR-931: a snapshot the subject builder refuses refuses the request.
        fsl_replay::spine::ClauseDisposition::Admit(
            fsl_semantics::model::observation::AdmissionFailure::Refused(record),
        ) if behaviours.is_some() => {
            return Err(RunCause::TlSubject(record.clone()));
        }
        _ => {
            if let fsl_replay::spine::ClauseDisposition::Compile(refusal) = &report.disposition {
                if let Some(limit) = refusal.limit() {
                    return Err(RunCause::SpineRun(Box::new(
                        fsl_replay::spine::RunRefusal::Compile(Box::new(
                            fsl_replay::spine::CompileRefusal::Limit(limit.clone()),
                        )),
                    )));
                }
            }
            let mut output_owner = package_run::output_owner();
            return output::clause_report(
                report,
                &selection,
                &mut output_owner,
                accounting,
                cancel,
            );
        }
    };
    let record = tl::lower(valuation, &source, &lowering, &mut exec)?;
    poll_cancel(cancel)?;
    Ok(RunResult {
        exit_code: record.exit_code,
        value: NativeResult::lowering_document(&tl::document(record.record))
            .map_err(RunCause::Output)?,
        outcome: None,
        requirements: None,
        sources,
    })
}

/// Admit only the backend this command route can execute.
#[implements("FR-296-AC-5")]
fn require_interpreter(backend: Option<filament_eval::ExecutionBackendChoice>) -> Result<()> {
    if let Some(backend) =
        backend.filter(|backend| *backend != filament_eval::ExecutionBackendChoice::Interpreter)
    {
        return Err(RunCause::SpineRun(Box::new(
            fsl_replay::spine::RunRefusal::Unsupported(filament_eval::UnsupportedEntry {
                backend,
                cause: filament_eval::UnsupportedCause::NotSupplied,
            }),
        )));
    }
    Ok(())
}

/// Execute and render through the native route. The corpus also needs the
/// settled report's exact correction ledger, after result admission succeeds.
#[implements("FR-1076-AC-2")]
fn execute_prepared_clause(
    prepared: PreparedClauseRun,
    cancel: &filament_exact::Cancel,
    probe: Option<&std::cell::Cell<Option<fsl_eval::temporal::FiniteWindowProbe>>>,
) -> Result<(RunResult, fsl_replay_clause::spine::clause::ClauseRunReport)> {
    execute_prepared_clause_with_phases(prepared, cancel, probe, None)
}

fn execute_prepared_clause_with_phases(
    prepared: PreparedClauseRun,
    cancel: &filament_exact::Cancel,
    probe: Option<&std::cell::Cell<Option<fsl_eval::temporal::FiniteWindowProbe>>>,
    phases: Option<AnalyzePhaseObserver<'_>>,
) -> Result<(RunResult, fsl_replay_clause::spine::clause::ClauseRunReport)> {
    use fsl_replay_clause::spine::clause::{run_clause_observing_phases, ClauseRunPhase};

    let PreparedClauseRun {
        request, sources, ..
    } = prepared;
    let accounting = request.accounting;
    let mut source_map = None;
    let run = fsl_replay::spine::ClauseRun {
        source_map: Some(&mut source_map),
        ..fsl_replay::spine::ClauseRun::from(*request)
    };
    let (mut report, selection) = match (probe, phases) {
        (Some(capture), _) => {
            fsl_replay_clause::spine::clause::run_clause_with_finite_window_probe(
                run, cancel, capture,
            )
        }
        (None, Some(observe)) => run_clause_observing_phases(run, cancel, &|phase, elapsed| {
            let phase = match phase {
                ClauseRunPhase::Preparation => AnalyzePhase::Preparation,
                ClauseRunPhase::LassoEvaluation => AnalyzePhase::Evaluation,
            };
            observe(AnalyzePhaseObservation { phase, elapsed });
        }),
        (None, None) => fsl_replay::spine::run_clause_with_cancel_and_selection(run, cancel),
    }
    .map_err(|error| RunCause::ClauseRequest {
        member: "clause".to_owned(),
        reason: error.to_string(),
    })?;
    let _settlement = AnalyzePhase::Settlement.begin(phases);
    let mut result = output::render_clause_report(
        &mut report,
        &selection,
        &mut package_run::output_owner(),
        accounting,
        cancel,
    )?;
    result.sources = sources.with_source_map(source_map);
    Ok((result, report))
}

#[implements("FR-296-AC-4", "FR-296-AC-5", "FR-100-AC-27")]
#[implements("FR-296-AC-7", "FR-296-AC-9", "FR-296-AC-10")]
fn execute_prepared(
    prepared: PreparedRun,
    settle: &settle::Settle<'_, '_>,
    execution: Option<RunExecution<'_>>,
    stop_at: Option<filament_eval::StopAtStep>,
    phases: Option<AnalyzePhaseObserver<'_>>,
) -> Result<RunResult> {
    poll_cancel(settle.cancel)?;
    let execution_backend = execution.map(|selected| selected.backend);
    if !matches!(prepared, PreparedRun::Function(_)) {
        require_interpreter(execution_backend)?;
    }
    let prepared = match prepared {
        PreparedRun::Function(prepared) => prepared,
        PreparedRun::TlLowering(prepared) => return execute_lowering(*prepared, settle.cancel),
        PreparedRun::Package(prepared) => {
            return package_run::execute_with_settle(*prepared, settle);
        }
        PreparedRun::ModelBasedTest(prepared) => {
            return Ok(RunResult {
                exit_code: prepared.exit_code,
                value: prepared.value,
                outcome: None,
                requirements: None,
                sources: prepared.sources,
            });
        }
        PreparedRun::RefinementTransfer(prepared) => {
            return transfer::execute(*prepared, settle);
        }
        PreparedRun::Clause(prepared) => {
            return execute_prepared_clause_with_phases(*prepared, settle.cancel, None, phases)
                .map(|(result, _)| result);
        }
    };
    let mut prepared = *prepared.data;
    if let Some(execution_backend) = execution_backend {
        prepared.call.backend = execution_backend;
    }
    let source = &prepared.source;
    let compile_failure = |refusal: Box<fsl_replay::spine::RunRefusal>| match *refusal {
        fsl_replay::spine::RunRefusal::Compile(compile_refusal) => {
            spine_run_failure(source, prepared.libraries.iter(), *compile_refusal)
        }
        other => RunCause::SpineRun(Box::new(other)),
    };
    let objects = fsl_semantics::model::object_environment::ObjectEnvironment::default();
    let request = || fsl_replay::spine::RunRequest {
        integer_division: prepared.integer_division,
        execution: execution.map(|selected| fsl_replay::backends::ExecutionSupply {
            backends: selected.implementations,
            prepare: &prepared.prepare,
        }),
        profile_catalog: Some(fsl_replay::spine::ProfileCatalogInput {
            catalog: &prepared.extension_catalog,
            limits: fsl_semantics::library::bundle::ResolvedPackageLimits::default(),
        }),
        ..fsl_replay::spine::RunRequest::new(
            fsl_replay::CompileUnit {
                source: source.source().identity().clone(),
                package_name: package_name(source.source().identity()),
                path: source.source().path(),
                bytes: source.source().text().as_bytes(),
            },
            &prepared.packages,
            &prepared.dependencies,
            prepared.limits,
            &prepared.call,
            &objects,
            settle.cancel,
        )
    };
    let bounds = fsl_replay_spine::route::route_bounds(prepared.call.accounting, settle.cancel);
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let Some(selection) = &prepared.requirements else {
        // FR-960: a call without `requirements` settles no item, and its run
        // is exactly FR-100's.
        let outcome = match stop_at {
            Some(stop_at) => fsl_replay::spine::run_with_stop_at_step(request(), &exec, stop_at),
            None => fsl_replay::spine::run(request()),
        }
        .map_err(compile_failure)?;
        let mut result = output::spine_run_result(
            &exec,
            source,
            &prepared.call.function,
            outcome.outcome,
            outcome.backend,
            None,
            Some(package_run::output_owner()),
        )?;
        result.sources = crate::Sources::from_sources(
            std::iter::once(source.source().clone())
                .chain(prepared.models.iter().map(|model| model.source().clone()))
                .chain(
                    prepared
                        .libraries
                        .iter()
                        .map(|library| library.source().clone()),
                ),
        );
        return Ok(result);
    };
    // FR-961 step 3 to 5: the call runs through FR-395's
    // `run_with_requirements`, and its items are settled on the same compile.
    let settle_items = |checked: &fsl_replay::spine::CheckedUnit,
                        members: &fsl_replay::CallRequirements| {
        settle::settle_call(
            checked,
            members,
            selection,
            &prepared.packages,
            &prepared.extension_catalog,
            prepared.item_limits,
            settle,
            CertificationPolicy::for_profile_selected(
                prepared.certification_override,
                checked
                    .package()
                    .checker_record()
                    .assurance_profile_selected(),
            ),
        )
    };
    // FR-961-AC-5: a caller's held interruption stops the call before it is
    // evaluated; only its items are settled, from the compile.
    if let Some(cause) = settle.stopped {
        let settled = fsl_replay::compile_with_requirements(request(), &exec, settle_items)
            .map_err(compile_failure)??;
        return Err(output::stopped_call_publication(settled, cause));
    }
    let (ran, settled) = fsl_replay::run_with_requirements(request(), &exec, settle_items)
        .map_err(compile_failure)?;
    let backend = ran.backend();
    let (outcome, _) = ran.into_parts();
    let mut result = output::spine_run_result(
        &exec,
        source,
        &prepared.call.function,
        outcome,
        backend,
        Some(settled?),
        Some(package_run::output_owner()),
    )?;
    result.sources = crate::Sources::from_sources(
        std::iter::once(source.source().clone())
            .chain(prepared.models.iter().map(|model| model.source().clone()))
            .chain(
                prepared
                    .libraries
                    .iter()
                    .map(|library| library.source().clone()),
            ),
    );
    Ok(result)
}

/// The value limits a clause run evaluates under: the caller's override of a
/// setting, else the request's `clause.bounds` member, else the default
/// (FR-312).
fn clause_value_limits(
    clause: &wire::ClauseRun,
    overrides: &RequestOverrides<'_>,
) -> Result<filament_exact::ValueLimits> {
    if let Some(member) = clause.bounds.call_only_member() {
        return Err(RunCause::ClauseRequest {
            member: format!("clause.bounds.{member}"),
            reason: "a clause run applies value limits only".to_owned(),
        });
    }
    Ok(overrides.value_limits_over(
        clause
            .bounds
            .value_limits(fsl_replay_base::limits::default_value_limits()),
    ))
}

/// FR-100, FR-650: the spine call a request's `call` names, its arguments in
/// the run value form, before any snapshot is read.
fn read_call(
    call: &wire::Call,
    request: &wire::Request,
    overrides: &RequestOverrides<'_>,
) -> Result<fsl_replay::spine::Call> {
    // Canonical run values are objects; the typed reader closes their
    // member sets against each parameter after the program is checked.
    let wire_arguments = call
        .arguments
        .iter()
        .enumerate()
        .map(|(index, argument)| {
            if !argument.value.is_object() {
                return Err(RunCause::ClauseRequest {
                    member: format!("/call/arguments/{index}/value"),
                    reason: "expected a typed canonical value object".to_owned(),
                });
            }
            Ok(fsl_replay::spine::WireArgument {
                parameter: argument.parameter.clone(),
                value: argument.value.clone(),
                selected_object: None,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let mut spine_call = fsl_replay::spine::Call::new(
        call.function.clone(),
        Vec::new(),
        overrides.value_limits_over(
            call.bounds
                .value_limits(fsl_replay_base::limits::default_value_limits()),
        ),
        request.limits.supplied.unwrap_or_default(),
    );
    spine_call.wire_arguments = wire_arguments;
    spine_call.canonical_values = true;
    spine_call.storage = call.bounds.storage(spine_call.storage);
    let live = call.live_occurrences().ok_or_else(|| RunCause::ClauseRequest {
        member: "/call/bounds/live_occurrences".to_owned(),
        reason: "bounds and evaluation both state the live-occurrence limit".to_owned(),
    })?;
    spine_call.live_occurrences = overrides.live_occurrences_over(live);
    Ok(spine_call)
}

/// FR-1047 "A selected source with no run member": the request selects
/// exactly one of `program` and `package`, and carries no member that selects
/// a run. `export_evidence` is not one at a run-reader entry.
fn selects_no_run_member(request: &wire::Request) -> bool {
    request.program.is_some() != request.package.is_some()
        && request.call.is_none()
        && request.clause.is_none()
        && request.items.is_none()
        && request.tl_lowering.is_none()
        && request.synthesis.is_none()
        && request.verification_plan.is_none()
        && request.model_based_test.is_none()
        && request.refinement_transfer.is_none()
}

/// FR-031-AC-6: an extracted program carries exactly one clause binding.
#[cfg(feature = "filament-extraction")]
fn check_extraction_clause_count(program: &wire::Program) -> Result<()> {
    if program.extraction.is_some() && program.clauses.len() != 1 {
        return Err(RunCause::ExtractionClauseCount {
            actual: program.clauses.len(),
        });
    }
    Ok(())
}

/// FR-100: the request's `program`; a request selecting neither `program`
/// nor `package` refuses `invalid-request` naming `program`.
fn required_program(request: &wire::Request) -> Result<&wire::Program> {
    request
        .program
        .as_ref()
        .ok_or_else(|| RunCause::ClauseRequest {
            member: "program".to_owned(),
            reason: "a request selects exactly one of program and package".to_owned(),
        })
}

/// The package name a program compiles under: its source identity's
/// `identity` label.
fn package_name(identity: &fsl_foundation::source::SourceIdentity) -> String {
    identity
        .label(fsl_foundation::source::SourceLabel::Identity)
        .to_owned()
}

fn canonical_unit_source(sources: &[FormalSource]) -> Option<&FormalSource> {
    sources.iter().min_by(|left, right| {
        use fsl_foundation::source::SourceLabel;
        left.source()
            .identity()
            .label(SourceLabel::Authority)
            .as_bytes()
            .cmp(
                right
                    .source()
                    .identity()
                    .label(SourceLabel::Authority)
                    .as_bytes(),
            )
            .then_with(|| {
                left.source()
                    .identity()
                    .label(SourceLabel::Identity)
                    .as_bytes()
                    .cmp(
                        right
                            .source()
                            .identity()
                            .label(SourceLabel::Identity)
                            .as_bytes(),
                    )
            })
    })
}

/// A spine compile refusal from a `1-draft` `run`, located over the source
/// its region is in (the program's or one library's), the same rendering
/// `complete` uses for `compile` (FR-100 mirrors FR-027).
fn spine_run_failure<'a>(
    source: &'a FormalSource,
    libraries: impl Iterator<Item = &'a FormalSource>,
    refusal: fsl_replay::spine::CompileRefusal,
) -> RunCause {
    let located = refusal
        .region()
        .and_then(|region| {
            std::iter::once(source)
                .chain(libraries)
                .find(|candidate| candidate.source().reference() == region.source())
        })
        .unwrap_or(source);
    RunCause::Spine(Box::new(SpineFailure {
        source: located.source().identity().clone(),
        path: located.source().path().to_owned(),
        span: refusal
            .region()
            .and_then(|region| located.source().render(region)),
        refusal,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_semantic_value::catalog::InternalFault;
    use ix_trace_rs::trace;

    #[trace("FR-940-AC-39", "FR-621-AC-17")]
    #[test]
    fn public_run_cause_text_names_limit_and_catalog_without_debug_payloads() {
        let node = fsl_package::CheckedNodeId {
            package: "internal-package-id".into(),
            path: Vec::new(),
            ordinal: 91,
        };
        let ambiguous = RunCause::AnalyzeAmbiguousTimedPrecondition { node, count: 2 };
        let ambiguous_text = ambiguous.to_string();
        assert!(
            ambiguous_text.contains("2 matching preconditions"),
            "{ambiguous_text}"
        );
        assert!(
            !ambiguous_text.contains("internal-package-id"),
            "{ambiguous_text}"
        );
        assert!(
            !ambiguous_text.contains('{') && !ambiguous_text.contains('}'),
            "{ambiguous_text}"
        );

        let admission = RunCause::PlanOutputAdmission(
            fsl_foundation::budget::OutputAdmissionFailure::ProjectedNodes {
                limit: 1,
                consumed: 1,
                requested: 2,
            },
        );
        let admission_text = admission.to_string();
        assert!(
            admission_text.contains("projected_nodes limit 1 reached"),
            "{admission_text}"
        );
        assert!(
            !admission_text.contains("ProjectedNodes"),
            "{admission_text}"
        );

        let emission =
            RunCause::AnalyzeEmission(fsl_analyze::analyze::GraphUnavailable::NotEmitted);
        let emission_text = emission.to_string();
        assert!(emission_text.contains("invalid_package"), "{emission_text}");
        assert!(!emission_text.contains("NotEmitted"), "{emission_text}");

        let model = RunCause::ModelPackageInput(Box::new(
            fsl_semantics::model::normalize::ModelRefusal::type_mismatch(
                "internal variant".to_owned(),
                "public text".to_owned(),
            ),
        ));
        let model_text = model.to_string();
        assert!(
            model_text.contains("internal variant does not conform to public text"),
            "{model_text}"
        );
        assert!(!model_text.contains("TypeMismatch"), "{model_text}");
        assert!(
            !model_text.contains('{') && !model_text.contains('}'),
            "{model_text}"
        );
    }

    #[test]
    fn monitor_run_error_message_uses_the_monitor_document_text() {
        let refusal = fsl_analyze::monitor::MonitorRefusal::UnknownClause {
            name: "Safety".to_owned(),
        };
        let expected = refusal.document().diagnostics()[0].message().to_owned();
        let error = RunError::new(
            fsl_replay::Operation::Monitor,
            RunCause::MonitorRefused(Box::new(refusal)),
            crate::Sources::default(),
        );
        let public = error.value().expect("monitor refusal serializes");
        let message = public["message"]
            .as_str()
            .expect("public message is a string");
        assert_eq!(message, expected);
        assert!(!message.contains("UnknownClause"), "{message}");
        assert!(
            !message.contains('{') && !message.contains('}'),
            "{message}"
        );
    }

    #[test]
    fn extension_dependency_run_error_uses_the_component_diagnostic() {
        let invalid = filament_semantic_value::selection::DefinitionRef::new("", "identity")
            .expect_err("empty authorities are refused");
        let error = RunError::new(
            fsl_replay::Operation::Execute,
            extension_dependency_cause(invalid),
            crate::Sources::default(),
        );
        let public = error.value().expect("extension refusal serializes");
        let message = public["message"]
            .as_str()
            .expect("public message is a string");
        assert!(
            message.contains("invalid definition authority"),
            "{message}"
        );
        assert!(!message.contains("Authority"), "{message}");
        assert!(
            !message.contains('{') && !message.contains('}'),
            "{message}"
        );
    }

    /// A boxed error payload is a size choice only: `source()` still yields
    /// the payload's own type, so a caller's downcast finds it.
    #[trace("FR-621-AC-42")]
    #[test]
    fn boxed_error_payloads_stay_downcastable_through_source() {
        use std::error::Error as _;

        let join = AnalyzeReadError::from(fsl_package_base::NativeJoinFailure::UnitDefinitions {
            setting: fsl_foundation::Setting::EmitOutputBytes,
        });
        assert!(join
            .source()
            .is_some_and(|source| source.is::<fsl_package_base::NativeJoinFailure>()));

        let clause = RunCause::clause_output(fsl_replay::spine::NativeRunResultError::Witness(
            fsl_replay::CauseCodecError::Shape("record"),
        ));
        assert!(clause
            .source()
            .is_some_and(|source| source.is::<fsl_replay::spine::NativeRunResultError>()));

        let codec = fsl_replay::CauseCodecError::Empty("result row");
        let replay = RunCause::ReplayOutput {
            row_position: 0,
            error: Box::pin(codec),
        };
        assert!(replay
            .source()
            .is_some_and(|source| source.is::<fsl_replay::CauseCodecError>()));
    }

    #[trace("NFR-141-AC-5", "NFR-141-AC-30")]
    #[test]
    fn command_package_inputs_parse_each_formal_document_once() {
        let bytes = include_bytes!("../../tests/fixtures/spine-model.semantic-ir.json");
        let native = fsl_foundation::SourceIdentity::new("agent-ix", "ix://acme/orders");
        let source = Source::read(native, "orders.json", bytes, bytes.len())
            .expect("the package source reads");
        let document = filament_contract_model::SourceDocumentId::new("orders.json")
            .expect("the formal document identity is valid");
        let revision = filament_contract_model::SourceRevision::new(1)
            .expect("the formal revision is positive");
        let formal = filament_contract_model::SourceIdentity::new(document, revision);
        let sources = [FormalSource::new(source, formal)];
        let selections = [("acme/orders".to_owned(), PathBuf::from("orders.json"))];
        let directory = tempfile::tempdir().expect("a temporary intake root");
        let intake = intake_with_bytes(directory.path(), FileCounts::default(), bytes.len())
            .expect("the bounded input fixture is admitted");
        let packages = package_input_from_formal_sources(&intake, &selections, &sources)
            .expect("command package inputs are assembled");
        let (_, _) = fsl_semantics::model::intake::admit(
            "acme/orders",
            &packages,
            fsl_foundation::IntakeLimits::default(),
        )
        .expect("the request package admits");
        assert_eq!(packages.parse_count(), 1);
    }

    /// FR-267-AC-17, FSpec FR-352-AC-13: an extraction whose source map has
    /// no segments is refused naming `extraction.map.segments`, an invalid
    /// request at exit 20, and writes no extraction record.
    #[cfg(feature = "filament-extraction")]
    #[trace("FR-267-AC-17")]
    #[test]
    fn an_extraction_with_no_map_segments_is_refused_at_the_member() {
        let text = "# Doc\n\n## Invariants\n\n### empty\n```ix:native\n```\n";
        let identity = fsl_foundation::SourceIdentity::new("agent-ix", "ix://example/empty");
        let original =
            fsl_foundation::Source::read(identity, "empty.md", text.as_bytes(), text.len())
                .expect("the fixture document reads");
        let context = fsl_source::clause_context("example/empty", &original)
            .expect("the clause-only context validates");
        let extracted = fsl_source::extract(
            original,
            &context,
            fsl_source::SourceSelection {
                clause_id: "empty".to_owned(),
                package: "example/empty".to_owned(),
                body: fsl_foundation::SourceIdentity::new("agent-ix", "empty-body"),
            },
            fsl_source::SourceReadLimits::default(),
        )
        .expect("an empty fence extracts");
        let envelope = serde_json::json!({"request": {"program": {
            "extraction": {"body": {"document": "Body"}},
            "clauses": [{"clause": "empty", "package": "example/empty"}],
        }}});
        let source = fsl_replay::spine::ClauseRunSource::Extracted(extracted);
        let Err(cause) = extraction_record(&source, &envelope) else {
            panic!("a map with no segments must be refused");
        };
        assert!(
            matches!(
                &cause,
                RunCause::ClauseRequest { member, .. } if member == "extraction.map.segments"
            ),
            "{cause:?}"
        );
        assert_eq!(cause.category().exit_code(), 20);
    }

    /// FR-286-AC-15: the command's forms wrapper preserves a blank source
    /// label without inventing a region, and retains the exact region for a
    /// located model-unit source diagnostic.
    #[test]
    #[trace("TC-3112", "FR-286-AC-15")]
    fn model_unit_source_projection_preserves_optional_region_and_blank_label() {
        let blank = fsl_forms::cst::diagnostic::read_source(
            fsl_foundation::SourceIdentity::new("", "model"),
            "model.fsl",
            b"",
            usize::MAX,
        )
        .expect_err("a blank authority is refused before reading source");
        let blank_json = serde_json::to_value(model_unit_outcome_diagnostic(&blank))
            .expect("the blank-label outcome diagnostic serializes");
        assert_eq!(blank_json["cause"], "blank-label");
        assert_eq!(blank_json["label"], "authority");
        assert!(blank_json["locus"].is_null(), "{blank_json}");

        let parsed = fsl_forms::cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("agent-ix", "test:model"),
            "model.fsl",
            b"@",
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("the source is read");
        let diagnostics = parsed.diagnostics();
        let [located] = diagnostics.as_slice() else {
            panic!("one invalid-token diagnostic is retained");
        };
        let located_json = serde_json::to_value(model_unit_outcome_diagnostic(located))
            .expect("the located outcome diagnostic serializes");
        assert_eq!(located_json["locus"]["kind"], "region");
        assert_eq!(located_json["locus"]["start"], 0);
        assert_eq!(located_json["locus"]["end"], 1);
        assert!(located_json.get("label").is_none(), "{located_json}");
    }

    /// FR-621-AC-17: a result whose package has no graph for its node ids ends
    /// the run with the emission cause and a category that is no internal
    /// failure; an id with no held form stays an analyze fault.
    #[test]
    #[trace("TC-3154", "FR-621-AC-17", "FR-254-AC-17")]
    fn a_package_without_a_graph_ends_the_run_with_the_typed_emission_cause() {
        use fsl_analyze::analyze::document::HeldIdentityError;
        use fsl_analyze::analyze::GraphUnavailable;
        let cause = identity_cause(HeldIdentityError::NoGraph(GraphUnavailable::EmitRefused(
            Box::new(fsl_package_base::EmitRefusal::OutputLimit(
                fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::EmitOutputBytes,
                    1,
                    2,
                ),
            )),
        )))
        .expect("NoGraph retains an emission cause without a route stop");
        assert!(matches!(
            cause,
            RunCause::AnalyzeEmission(GraphUnavailable::EmitRefused(_))
        ));
        assert_eq!(cause.code(), Code::StageLimitExceeded);
        let stop = filament_exact::Stop::Cancelled {
            cause: filament_exact::CancelCause::Requested,
        };
        assert!(matches!(
            identity_cause(HeldIdentityError::Stopped(stop.clone())),
            Err(actual) if actual == stop
        ));
        let clock = RunError::new(
            fsl_replay::Operation::Analyze,
            identity_cause(HeldIdentityError::NoGraph(GraphUnavailable::EmitRefused(
                Box::new(fsl_package::clock_claim_unnamed()),
            )))
            .expect("NoGraph retains a clock cause without a route stop"),
            crate::Sources::default(),
        );
        let clock_document = clock.outcome_document();
        let outcome = crate::outcome_format::outcome_document_value(&clock_document)
            .expect("the typed clock refusal serializes");
        assert_eq!(outcome["diagnostics"][0]["code"], "unsupported_construct");
        assert_eq!(outcome["diagnostics"][0]["cause"], "not-yet-implemented");
        assert_eq!(outcome["items"], serde_json::json!([]));
        assert!(outcome["result"].is_null());
        assert_ne!(
            cause.category(),
            filament_semantic_value::catalog::Category::InternalFailure
        );
        assert!(matches!(
            identity_cause(HeldIdentityError::NotInGraph(String::new()))
                .expect("NotInGraph does not carry a route stop"),
            RunCause::AnalyzeFault
        ));
    }

    /// FR-869: a raised `s1.input_bytes` raises check's source read
    /// ceiling, so the S1 limit is the bound that refuses.
    #[test]
    #[trace("TC-2457")]
    fn check_source_read_ceiling_never_undercuts_the_s1_limit() {
        assert_eq!(check_source_read_ceiling(0), TOTAL_BYTES);
        assert_eq!(check_source_read_ceiling(TOTAL_BYTES), TOTAL_BYTES);
        assert_eq!(check_source_read_ceiling(TOTAL_BYTES + 1), TOTAL_BYTES + 1);
    }

    fn fault_error(stage: &'static str, invariant: &'static str) -> RunError {
        RunError::new(
            fsl_replay::Operation::Execute,
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(
                InternalFault::new(stage, invariant),
            ))),
            crate::Sources::default(),
        )
    }

    #[test]
    #[trace("FR-862-AC-3", "TC-2443")]
    fn replay_row_output_failure_projects_internal_failure_without_partial_result() {
        for row_position in [0, 1, 17] {
            let codec = fsl_replay::CauseCodecError::Empty("result row");
            let error = RunError::new(
                fsl_replay::Operation::Replay,
                RunCause::ReplayOutput {
                    row_position,
                    error: Box::pin(codec),
                },
                crate::Sources::default(),
            );
            let replay_document = error.outcome_document();
            let outcome = crate::outcome_format::outcome_document_value(&replay_document)
                .expect("failure outcome JSON");
            assert_eq!(error.category().exit_code(), 30);
            assert_eq!(outcome["category"], "internal-failure");
            assert_eq!(outcome["last_stage"], serde_json::Value::Null);
            assert_eq!(outcome["result"], serde_json::Value::Null);
            assert!(outcome.get("results").is_none(), "{outcome}");
            assert_eq!(outcome["diagnostics"].as_array().unwrap().len(), 1);
            assert_eq!(outcome["diagnostics"][0]["code"], "output-failure");
            assert_eq!(outcome["diagnostics"][0]["cause"], "output-failure");
            assert_eq!(
                outcome["diagnostics"][0]["message"],
                format!("replay result row at position {row_position} did not serialize: the member result row is empty"),
                "{outcome}"
            );
            let command = error.value().expect("command error document");
            assert_eq!(command["stage"], "output");
            assert_eq!(command["code"], "output-failure");
        }
    }

    /// A package the strict reader refuses, found on the analyze route, stops
    /// the run with the reader's own code, cause and pointer and that code's
    /// exit, never as a runtime invariant (exit 30).
    #[test]
    #[trace("FR-286-AC-2")]
    fn a_refused_analyze_package_keeps_its_own_code_cause_pointer_and_exit() {
        let error = RunError::new(
            fsl_replay::Operation::Analyze,
            RunCause::AnalyzeRefused(Box::new(fsl_analyze::analyze::AnalyzeRefusal::Package(
                fsl_package::PackageAdmissionRefusal {
                    limit: None,
                    code: Code::InvalidPackage,
                    cause: Some(filament_contract_model::CheckedPackageRefusalCause::InvalidValue),
                    pointer: Some("/claim_names/2".to_owned()),
                    identity: None,
                    reader_failure: None,
                },
            ))),
            crate::Sources::default(),
        );
        let refusal_document = error.outcome_document();
        let outcome = crate::outcome_format::outcome_document_value(&refusal_document)
            .expect("refusal outcome JSON");
        assert_eq!(error.cause.code(), Code::InvalidPackage);
        assert_eq!(error.category().exit_code(), 20);
        let diagnostic = &outcome["diagnostics"][0];
        assert_eq!(diagnostic["code"], "invalid_package");
        assert_eq!(diagnostic["cause"], "invalid-value");
        assert_eq!(diagnostic["details"]["path"], "/claim_names/2");
    }

    /// FR-100 "Internal failure at S6a" (FND-013): the `CheckedInvariant`
    /// kernel refusal's own fault envelope -- stage `call`, code
    /// `runtime_invariant`, `details {stage, invariant}` naming
    /// `S6a`/`checked-program-invariant`, exit 30.
    #[test]
    #[trace("TC-452", "FR-100-AC-9")]
    fn checked_invariant_fault_envelope_exits_30() {
        let error = fault_error("S6a", "checked-program-invariant");
        assert_eq!(error.category().exit_code(), 30);
        let value = error.value().unwrap();
        assert_eq!(value["stage"], "call");
        assert_eq!(value["code"], "runtime_invariant");
        assert_eq!(
            value["details"],
            serde_json::json!({"stage": "S6a", "invariant": "checked-program-invariant"})
        );
    }

    /// FR-100 "Internal failure at S6a" (FND-013): `CallFailure::Fault`'s
    /// forwarded envelope (`convert_call_failure`) carries whatever
    /// stage/invariant the S6a caller named, still stage `call`, code
    /// `runtime_invariant`, exit 30.
    #[test]
    #[trace("TC-452", "FR-100-AC-9", "TC-786", "FR-100-AC-11")]
    fn call_failure_fault_envelope_exits_30() {
        let error = fault_error("call", "spine-run-supplies-admitted-name-and-arity");
        assert_eq!(error.category().exit_code(), 30);
        let value = error.value().unwrap();
        assert_eq!(value["stage"], "call");
        assert_eq!(value["code"], "runtime_invariant");
        assert_eq!(
            value["details"],
            serde_json::json!({
                "stage": "call",
                "invariant": "spine-run-supplies-admitted-name-and-arity",
            })
        );
    }

    #[test]
    #[trace("FR-276-AC-5", "FR-277-AC-4", "FR-285-AC-3")]
    fn spine_stop_refusals_keep_their_category_and_original_cause() {
        use filament_exact::{CancelCause, PhysicalStop, Stop};
        use fsl_replay::spine::RunRefusal;

        let stop = Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: 23,
        });
        let stopped = RunError::new(
            fsl_replay::Operation::Check,
            RunCause::SpineRun(Box::new(RunRefusal::KernelStop(stop.clone()))),
            crate::Sources::default(),
        );
        assert!(matches!(
            &stopped.cause,
            RunCause::SpineRun(refusal)
                if matches!(refusal.as_ref(), RunRefusal::KernelStop(actual) if actual == &stop)
        ));
        assert_eq!(
            stopped.category(),
            filament_semantic_value::catalog::Category::Incomplete
        );
        let stopped_wire =
            crate::outcome_format::outcome_document_value(&stopped.outcome_document())
                .expect("the kernel stop outcome encodes");
        assert_eq!(stopped_wire["diagnostics"][0]["code"], "resource_exhausted");
        assert_eq!(stopped_wire["diagnostics"][0]["cause"], "allocation-failed");

        let cancelled = RunError::new(
            fsl_replay::Operation::Check,
            RunCause::SpineRun(Box::new(RunRefusal::Cancelled(CancelCause::Deadline))),
            crate::Sources::default(),
        );
        assert_eq!(
            cancelled.category(),
            filament_semantic_value::catalog::Category::Incomplete
        );
        let cancelled_wire =
            crate::outcome_format::outcome_document_value(&cancelled.outcome_document())
                .expect("the cancellation outcome encodes");
        assert_eq!(cancelled_wire["diagnostics"][0]["code"], "cancelled");
        assert_eq!(cancelled_wire["diagnostics"][0]["cause"], "deadline");

        let failed = RunError::new(
            fsl_replay::Operation::Check,
            RunCause::SpineRun(Box::new(RunRefusal::Fault(InternalFault::new(
                "command-test",
                "front-end-fault",
            )))),
            crate::Sources::default(),
        );
        assert_eq!(
            failed.category(),
            filament_semantic_value::catalog::Category::InternalFailure
        );
        let failed_wire = crate::outcome_format::outcome_document_value(&failed.outcome_document())
            .expect("the fault outcome encodes");
        assert_eq!(failed_wire["diagnostics"][0]["code"], "runtime_invariant");
        assert_eq!(
            failed_wire["diagnostics"][0]["details"]["stage"],
            "command-test"
        );
        assert_eq!(
            failed_wire["diagnostics"][0]["details"]["invariant"],
            "front-end-fault"
        );
    }

    /// FSpec FR-323-AC-10 (TC-278 RE-13): a present `limits.supplied` has
    /// exactly one unsigned magnitude ceiling. Omitting the object selects
    /// the published default.
    #[test]
    #[trace("TC-721", "FR-255-AC-4")]
    fn limits_supplied_is_complete_and_u64_or_the_request_refuses() {
        use filament_semantic_value::supplied_stop::SuppliedLimits;
        let read = |text: &str| serde_json::from_str::<wire::CommandWireLimits>(text);
        assert_eq!(read("{}").expect("no limits").supplied, None);
        assert_eq!(
            read(r#"{"supplied":{"numeric_magnitude_bits":9}}"#)
                .expect("a complete object")
                .supplied,
            Some(SuppliedLimits::default().with_numeric_magnitude_bits(9))
        );
        for malformed in [
            r#"{"supplied":{}}"#,
            r#"{"supplied":{"numeric_magnitude_bits":-1}}"#,
            r#"{"supplied":{"numeric_magnitude_bits":1.5}}"#,
            r#"{"supplied":{"numeric_magnitude_bits":18446744073709551616}}"#,
            r#"{"supplied":{"numeric_magnitude_bits":null}}"#,
            r#"{"supplied":{"numeric_magnitude_bits":"64"}}"#,
            r#"{"supplied":{"numeric_magnitude_bits":1,"depth":1}}"#,
            r#"{"supplied":null}"#,
            r#"{"supplied":[1,2]}"#,
        ] {
            assert!(read(malformed).is_err(), "{malformed} must refuse");
        }
    }
}

#[cfg(test)]
mod bounded_reader_stop_tests {
    use super::inspect_handoff_result;
    use crate::checked_handoff;
    use filament_contract_model::CheckedPackageDispatchResult;
    use std::path::Path;

    #[test]
    fn inspect_preserves_a_bounded_reader_stop() {
        let stop = filament_exact::Stop::Cancelled {
            cause: filament_exact::CancelCause::Requested,
        };
        let error = checked_handoff::admit(CheckedPackageDispatchResult::Stopped(stop))
            .expect_err("a stopped reader must be surfaced");
        let outcome = inspect_handoff_result(Err(error), Path::new("handoff"), "handoff");

        let diagnostic = &outcome.diagnostics()[0];
        assert_eq!(diagnostic.code(), "cancelled");
        assert!(diagnostic.message().contains("Cancelled"));
    }
}

#[cfg(all(test, feature = "filament-extraction"))]
mod filament_fence_route_tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::fs;

    const MODULE: &str = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../tests/fixtures/quire-fences/modules/fixture-domain"
    );

    /// QSL-4967: a row's strings are FSL quoted text, so a guard with a
    /// no-break space or a NUL still lexes and decodes back.
    #[test]
    #[trace("FR-355-AC-17")]
    fn transition_row_strings_are_fsl_quoted_text() {
        let guard = "Ready\u{a0}\u{200b}\0\"\\".to_owned();
        let row = fsl_model_intake::TransitionRow {
            source: "Open".to_owned(),
            target: "Closed".to_owned(),
            trigger: "finish".to_owned(),
            guard: Some(guard.clone()),
        };
        let literal = transition_row_literal("M::t", &row);
        assert!(!literal.contains("\\u{"), "{literal}");
        assert!(!literal.contains("\\0"), "{literal}");
        let spelled = literal
            .split("guard: ")
            .nth(1)
            .and_then(|rest| rest.strip_suffix(" }"))
            .expect("the guard is the last member");
        assert_eq!(fsl_cst::token::decode_quoted(spelled), Some(guard));
    }

    #[test]
    #[trace("TC-901", "FR-355-AC-1", "FR-355-AC-5", "FR-355-AC-12")]
    fn check_fences_reads_only_named_artifacts_and_is_distinct_from_markdown_check() {
        let directory = tempfile::tempdir().expect("temporary CLI bundle");
        let root = directory.path();
        fs::create_dir_all(root.join("spec/functional")).expect("bundle folders");
        fs::write(
            root.join("spec/spec.md"),
            "---\norg: fixture\nname: domain\ntitle: Account test bundle\n---\n# Account test bundle\n",
        )
        .expect("bundle metadata");
        fs::write(
            root.join("spec/functional/account.md"),
            "---\nid: account\ntitle: Account\nobject: entity\ntype: entity\nname: Account\n---\n# Account\n\n## Properties\n\n| Field | Type | Multiplicity | Constraints |\n|-------|------|--------------|-------------|\n| account_id | Integer | 1 | identity |\n\n## Notes\n\n### display\n\n```text\nplain explanatory text\n```\n",
        )
        .expect("named artifact");
        fs::write(
            root.join("ignored.md"),
            "malformed frontmatter : [\n```filament\n(",
        )
        .expect("unlisted artifact");
        let root_arg = root.to_string_lossy().into_owned();
        let request = serde_json::json!({
            "argv": [
                "check", "--fences", "--root", root_arg.clone(),
                "--module-root", MODULE, "--alias", "Accounts",
                "spec/spec.md", "spec/functional/account.md"
            ]
        });
        let result = check_argv(
            root,
            request.to_string().as_bytes(),
            &RequestOverrides::default(),
            &mut fsl_replay::Operation::Execute,
            &filament_exact::Cancel::new(),
        )
        .expect("fence command parses")
        .expect("check route matches");
        let document = serde_json::to_value(result.value).expect("outcome JSON");
        assert_eq!(document["operation"], "check_fences");
        assert_eq!(document["category"], "success", "{document:#?}");
        assert_eq!(document["items"], serde_json::json!([]));

        let account = root.join("spec/functional/account.md");
        let authored = fs::read_to_string(&account)
            .expect("authored artifact")
            .replace("## Notes", "## Invariants")
            .replace(
                "```text\nplain explanatory text",
                "```filament\nself.account_id > 0",
            );
        fs::write(&account, authored).expect("positive Filament clause");
        let result = check_argv(
            root,
            request.to_string().as_bytes(),
            &RequestOverrides::default(),
            &mut fsl_replay::Operation::Execute,
            &filament_exact::Cancel::new(),
        )
        .expect("fence command parses")
        .expect("the named artifact's Filament clause checks");
        assert!(
            result.outcome.is_none(),
            "argv uses its existing wire-result carrier"
        );
        let document = serde_json::to_value(result.value).expect("outcome JSON");
        let items = document["items"].as_array().expect("fence report items");
        let [item] = items.as_slice() else {
            panic!("one authored Filament clause, got {document:#?}");
        };
        assert_eq!(item["clause"], "display");
        assert_eq!(item["category"], "success");
        let artifacts = ["spec/spec.md", "spec/functional/account.md"];
        let direct = check_fences(root, &root_arg, "Accounts", &[MODULE], &artifacts)
            .expect("same inventory through the direct entry");
        let outcome = direct.outcome.as_ref().expect("typed Check outcome");
        assert_eq!(
            crate::outcome_format::outcome_document_value(outcome).unwrap(),
            document
        );
        assert_eq!(serde_json::to_value(direct.value).unwrap(), document);
        for (modules, paths) in [(&[MODULE][..], &[][..]), (&[][..], &artifacts[..])] {
            let failure = check_fences(root, &root_arg, "Accounts", modules, paths)
                .expect_err("an empty inventory argument is refused");
            assert!(
                matches!(failure, RunCause::ClauseRequest { member, .. } if member == "--fences")
            );
        }
        let invalid = fs::read_to_string(&account)
            .expect("authored artifact")
            .replace("```filament", "```quire");
        fs::write(&account, invalid).expect("invalid authored clause tag");
        let refused = check_fences(root, &root_arg, "Accounts", &[MODULE], &artifacts)
            .expect("inventory refusal is a check outcome");
        let outcome = refused.outcome.as_ref().expect("typed inventory refusal");
        assert_eq!(
            outcome.category(),
            filament_semantic_value::catalog::Category::Refusal
        );
        assert_eq!(
            crate::outcome_format::outcome_document_value(outcome).unwrap(),
            serde_json::to_value(refused.value).unwrap()
        );

        let mixed = serde_json::json!({
            "argv": [
                "check", "--markdown", "--fences", "--root", root_arg,
                "--module-root", MODULE, "--alias", "Accounts",
                "spec/spec.md", "spec/functional/account.md"
            ]
        });
        let refusal = check_argv(
            root,
            mixed.to_string().as_bytes(),
            &RequestOverrides::default(),
            &mut fsl_replay::Operation::Execute,
            &filament_exact::Cancel::new(),
        )
        .expect_err("--markdown and --fences are distinct routes");
        assert!(matches!(refusal, RunCause::ClauseRequest { member, .. } if member == "--fences"));
    }
}
