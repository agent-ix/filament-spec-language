// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-100, FR-945, FR-1039: a `native-run/1` request that selects an existing
//! `filament.checked-package/v2` artifact through `package` in place of a
//! `program`.
//!
//! The strict checked-package reader admits the selected bytes against the
//! request's domain packages; the package's `lock` supplies the edition,
//! profiles and laws (the integer-division law included, FR-767) and its name
//! rows the function the `call` selects. The call runs over the
//! [`fsl_package::BarePackage`] of the admitted package. No source is read or
//! compiled, and no refusal falls back to source.

use ix_trace_rs::implements;
use std::path::Path;

use fsl_replay::CertificationPolicy;

use super::{output, wire, FileCounts, Result, RunCause, RunResult};

mod frame;
pub(crate) mod model_test;
mod plan;

/// The FR-517 files a `{directory}` selection reads.
const PACKAGE_FILE: &str = "checked-package.json";

/// The contract version the package route runs (FR-1039).
const CONTRACT_VERSION: &str = "filament.checked-package/v2";

/// A prepared call over a selected checked package: the admitted package,
/// its handoff witness rows when the selection is a directory, and the call.
pub struct PreparedPackageRun {
    pub(super) deadline: Option<super::analyze::deadline::PreparedDeadline>,
    dependencies: Vec<fsl_package::DependencyArtifact>,
    package: filament_contract_model::CheckedPackageV2,
    package_bytes: Vec<u8>,
    identities: Option<fsl_package::ReadIdentityRows>,
    equality: Option<fsl_package::ReadEqualityRows>,
    budget: fsl_eval::simulation::model::ReferenceExecution,
    definition_catalog: fsl_semantics::library::bundle::DefinitionCatalog,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    read_limits: fsl_package_base::V2ReadLimits,
    /// The originating request's resolved E4 output byte ceiling.
    emit_output_bytes: u64,
    work: Work,
    /// FR-1052: which of a call's item proofs settle `proved`.
    certification: CertificationPolicy,
    /// The limits its requirement items settle under.
    item_limits: fsl_analyze::analyze::AnalyzeLimits,
    /// The request's `package` selection, echoed by the result.
    selection: serde_json::Value,
    /// The domain package sources the request supplied.
    models: Vec<fsl_foundation::Source>,
    sources: Vec<fsl_foundation::Source>,
}

/// A package `tl_lowering` and the limits it runs under.
struct LoweringWork {
    lowering: super::tl::TlLowering,
    /// The `cross_evaluate.initial` snapshot.
    snapshot: Option<Vec<u8>>,
    observation_limits: fsl_semantics::model::observation::ObservationLimits,
    value_limits: filament_exact::ValueLimits,
}

/// What a package run does once the package is admitted.
enum Work {
    Plan(Box<plan::Work>),
    /// FR-945: call a function the package names.
    Call(
        Box<fsl_replay::spine::Call>,
        Option<super::requirements::Requirements>,
    ),
    /// FR-1039: lower a temporal clause the package names (FR-931).
    Lowering(Box<LoweringWork>),
    /// FR-1039: run a temporal clause the package names over record samples.
    Clause(Box<ClauseWork>),
    /// FR-1039: run a state clause the package names over its snapshot.
    State(Box<StateWork>),
    /// FR-1039: run a function the package names as a clause claim.
    Claim(Box<ClaimWork>),
    /// A model test over the admitted model input and original request limits.
    ModelTest(Box<model_test::Work>),
}

/// A `clause` run over a selected package: the clause, the trace it reads and
/// the selection the result echoes.
struct ClauseWork {
    /// The selection and trace the report echoes and evaluates.
    selection: fsl_replay_spine::spine::ClauseRunSelection,
    /// The snapshot documents the trace names.
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    observation_limits: fsl_semantics::model::observation::ObservationLimits,
    /// The run's value limits (FR-312 `bounds`).
    value_limits: filament_exact::ValueLimits,
    progress_capacity: u64,
}

/// A function claim over a selected package: the call it runs and the
/// selection the result echoes.
struct ClaimWork {
    call: fsl_replay::spine::Call,
    selection: fsl_replay_spine::spine::ClauseRunSelection,
}

/// A `clause` run of a state clause over a selected package: the selection
/// the source route reads, the documents it names and the limits it runs under.
struct StateWork {
    selection: StateSelection,
    /// The caller's path for the current snapshot, when retained.
    snapshot_path: Option<String>,
    /// The selection the result echoes.
    run_selection: fsl_replay_spine::spine::ClauseRunSelection,
    snapshots: std::collections::BTreeMap<fsl_semantics::model::observation::DocumentRef, Vec<u8>>,
    invocations:
        std::collections::BTreeMap<fsl_semantics::model::observation::DocumentRef, Vec<u8>>,
    observation_limits: fsl_semantics::model::observation::ObservationLimits,
    /// The run's value limits (FR-312 `bounds`).
    value_limits: filament_exact::ValueLimits,
}

enum StateSelection {
    Clause(fsl_semantics::model::observation::ClauseSelection),
    Frame {
        operation: fsl_replay::spine::OperationName,
        invocation: fsl_semantics::model::observation::DocumentRef,
    },
}

/// The output stage's own bound on the nodes it projects into one result. It
/// is a count of the output stage, not a share of evaluation work, and no
/// request setting raises it.
pub(super) const OUTPUT_PROJECTED_NODES: u64 = 1_000_000;

/// The owner of one result's output: the projected nodes the output stage
/// admits. Route storage owns canonical and retained bytes.
pub(super) fn output_owner() -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        projected_nodes: OUTPUT_PROJECTED_NODES,
    })
}

/// A kernel stop met on a package route, carried to the caller as the run's
/// stop: a cancellation as [`fsl_replay::spine::RunRefusal::Cancelled`], every
/// bound as its portable record. An allocation failure keeps its requested
/// size; a semantic stop here breaks the route's invariant.
pub(super) fn route_stop(
    ctx: &fsl_eval::context::EvalContext<'_>,
    stop: filament_exact::Stop,
) -> RunCause {
    use filament_exact::{PhysicalStop, Stop};
    use fsl_replay::spine::RunRefusal;
    let refusal = match stop {
        Stop::Cancelled { cause } => RunRefusal::Cancelled(cause),
        other => match ctx.portable_stop(other, None) {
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
                "package-route",
                "a-route-stop-is-a-bound-or-an-interruption",
            )),
        },
    };
    RunCause::SpineRun(Box::new(refusal))
}

fn route_exec_stop(exec: &fsl_foundation::exec::Exec<'_>, stop: filament_exact::Stop) -> RunCause {
    match exec.stop_record(stop) {
        Ok(record) => RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Stopped(record))),
        Err(_) => {
            RunCause::TlFault("a package route stop is recorded by its route root".to_owned())
        }
    }
}

fn package_model_failure(
    ctx: &fsl_eval::context::EvalContext<'_>,
    pointer: &str,
    failure: fsl_eval::simulation::model::PendingPackageForm,
) -> RunCause {
    use fsl_eval::simulation::model::PendingPackageForm;
    match failure {
        PendingPackageForm::Preparation(failure) => match *failure {
            fsl_package_read::input_preparation::InputPreparationFailure::Stop(stop) => {
                route_stop(ctx, stop)
            }
            failure => invalid(pointer, failure.to_string()),
        },
        PendingPackageForm::PlanProjection(
            fsl_package_read::bare_synthesis::PlanSynthesisReadFailure::Input(
                fsl_package_read::input_preparation::InputPreparationFailure::Stop(stop),
            ),
        ) => route_stop(ctx, stop),
        PendingPackageForm::Model(
            fsl_semantics::model::observation::AdmissionFailure::Stopped(stop),
        ) => route_stop(ctx, stop),
        PendingPackageForm::Model(
            fsl_semantics::model::observation::AdmissionFailure::Recorded(record),
        ) => super::ctx_stop_record(record),
        PendingPackageForm::World(failure) => match *failure {
            fsl_package_read::BareSelectionFailure::Slot(
                fsl_package_read::SlotSelectionFailure::Stopped(stop),
            ) => route_stop(ctx, stop),
            failure => invalid(pointer, format!("{failure:?}")),
        },
        failure => invalid(pointer, failure.to_string()),
    }
}

/// The bounds a package route runs under: the call's value limits over the
/// caller's cancellation handle, which already carries the route deadline.
fn route_bounds(
    value: filament_exact::ValueLimits,
    cancel: &filament_exact::Cancel,
) -> filament_exact::Bounds {
    fsl_replay_spine::route::route_bounds(value, cancel)
}

/// The package bytes and handoff rows admitted for a selected package. The
/// export route shares this reader so package execution and mapping apply the
/// same strict V2 admission and file/directory handoff rules.
pub(super) struct AdmittedCommandPackage {
    pub(super) dependencies: Vec<fsl_package::DependencyArtifact>,
    pub(super) package: filament_contract_model::CheckedPackageV2,
    pub(super) package_bytes: Vec<u8>,
    pub(super) identities: Option<fsl_package::ReadIdentityRows>,
    pub(super) equality: Option<fsl_package::ReadEqualityRows>,
    pub(super) budget: fsl_eval::simulation::model::ReferenceExecution,
    pub(super) definition_catalog: fsl_semantics::library::bundle::DefinitionCatalog,
    pub(super) packages: fsl_semantics::model::intake::ModelPackageInput,
    pub(super) model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    pub(super) read_limits: fsl_package_base::V2ReadLimits,
    pub(super) relationship_navigation: Option<std::collections::BTreeSet<String>>,
    pub(super) snapshot: Option<Vec<u8>>,
    /// The observation files [`admit_files`] read, in the order it was given.
    pub(super) observations: Vec<Vec<u8>>,
    pub(super) selection: serde_json::Value,
    pub(super) models: Vec<fsl_foundation::Source>,
    pub(super) sources: Vec<fsl_foundation::Source>,
}

impl PreparedPackageRun {
    #[implements("FR-287-AC-15")]
    pub(super) fn operation(&self) -> fsl_replay::Operation {
        match self.work {
            Work::Plan(_) => fsl_replay::Operation::Analyze,
            Work::Clause(_) | Work::State(_) | Work::Claim(_) => fsl_replay::Operation::Monitor,
            Work::Call(..) | Work::Lowering(_) | Work::ModelTest(_) => {
                fsl_replay::Operation::Execute
            }
        }
    }

    pub(super) fn bind_population_argument(
        &mut self,
        parameter: &str,
        object: fsl_semantics::model::observation::SelectedObject,
    ) -> Result<()> {
        let bind = |arguments: &mut [fsl_replay::spine::WireArgument]| {
            arguments
                .iter_mut()
                .find(|argument| argument.parameter == parameter)
                .map(|argument| argument.selected_object = Some(object.clone()))
                .ok_or_else(|| invalid("parameter", "the expanded argument names its parameter"))
        };
        match &mut self.work {
            Work::Call(call, _) => bind(&mut call.wire_arguments),
            // The claim echoes the selection it ran, which names the same
            // object the call resolves.
            Work::Claim(work) => {
                bind(&mut work.call.wire_arguments)?;
                match &mut work.selection {
                    fsl_replay_spine::spine::ClauseRunSelection::CanonicalFunction {
                        arguments,
                        ..
                    } => bind(arguments),
                    _ => Ok(()),
                }
            }
            _ => Err(invalid(
                "call",
                "a population argument belongs to a call or function selection",
            )),
        }
    }

    pub(super) fn sources(&self) -> crate::Sources {
        crate::Sources::from_sources(self.models.iter().chain(&self.sources).cloned())
    }
}

fn invalid(member: &str, reason: impl Into<String>) -> RunCause {
    RunCause::ClauseRequest {
        member: member.to_owned(),
        reason: reason.into(),
    }
}

/// FR-1039: a member the package route cannot decide refuses typed as
/// `unknown_required_feature`/`unsupported-feature` at `pointer`, with the
/// named `reason` in its message.
#[implements("FR-1039-AC-19", "FR-1039-AC-20", "FR-1039-AC-21")]
pub(super) fn unsupported_over_package(pointer: &str, reason: &str, message: &str) -> RunCause {
    RunCause::AnalyzePackage {
        code: fsl_foundation::Code::UnknownRequiredFeature,
        cause: Some("unsupported-feature".to_owned()),
        pointer: Some(pointer.to_owned()),
        message: format!("{message}: {reason}"),
    }
}

/// The request-stage refusal of a package the strict reader refused, with
/// the reader's pointer under `/request/package` (FR-1039).
#[implements("FR-1039-AC-7", "FR-110-AC-16", "FR-255-AC-51", "FR-286-AC-42")]
#[ix_trace_rs::string_edge]
fn package_refusal(refusal: fsl_package::PackageAdmissionRefusal) -> RunCause {
    if let Some(fsl_package::PackageAdmissionReaderFailure::Stopped(stop)) =
        refusal.reader_failure.as_deref()
    {
        return RunCause::NativeStop(stop.clone());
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
        let pointer = refusal
            .pointer
            .map(|pointer| format!("/request/package{pointer}"));
        let location = pointer.as_deref().unwrap_or("/request/package");
        return RunCause::PackageReadLimit {
            message: format!("stage_limit_exceeded at {location}: {limit}"),
            limit,
            pointer,
        };
    }
    let cause = refusal.reader_cause();
    let fsl_package::PackageAdmissionRefusal {
        code,
        pointer,
        identity,
        ..
    } = refusal;
    let label = match &cause {
        Some(cause) => format!("{}/{cause}", code.as_str()),
        None => code.as_str().to_owned(),
    };
    if let Some(identity) = identity {
        if let Some(pointer) = pointer
            .as_deref()
            .filter(|pointer| pointer.starts_with("/lock/dependency_selections/"))
        {
            let pointer = format!("/request/package{pointer}");
            return RunCause::AnalyzePackage {
                code,
                cause: cause.map(str::to_owned),
                pointer: Some(pointer.clone()),
                message: format!("{label} at {pointer}: no artifact evidence supplies {identity}"),
            };
        }
        // FR-1039: a recorded model selection with no `models` entry.
        return RunCause::AnalyzePackage {
            code,
            cause: cause.map(str::to_owned),
            pointer: Some("/request/models".to_owned()),
            message: format!("{label} at /request/models: no models entry supplies {identity}"),
        };
    }
    let pointer = format!("/request/package{}", pointer.unwrap_or_default());
    RunCause::AnalyzePackage {
        code,
        cause: cause.map(str::to_owned),
        message: format!("{label} at {pointer}"),
        pointer: Some(pointer),
    }
}

/// A selected path beneath the request's directory.
fn beneath(member: &str, path: &str) -> Result<String> {
    use std::path::Component;
    if path.is_empty()
        || Path::new(path).components().any(|component| {
            matches!(
                component,
                Component::ParentDir | Component::RootDir | Component::Prefix(_)
            )
        })
    {
        return Err(invalid(
            member,
            "must name a path beneath the request directory",
        ));
    }
    Ok(path.trim_end_matches('/').to_owned())
}

/// Read a `package` request (FR-1039 "Behavior"): every member that would
/// restate the package's records refuses before any selected file is opened;
/// then the package and the request's domain packages are read and the
/// strict reader admits the package.
#[implements("FR-1039-AC-1", "FR-1052-AC-17", "FR-1039-AC-20")]
pub(super) fn prepare(
    directory: &Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    dependent_bytes: usize,
    overrides: &super::RequestOverrides<'_>,
    cache: Option<&AdmissionCache>,
    cancel: &filament_exact::Cancel,
) -> Result<PreparedPackageRun> {
    validate_request(request)?;
    let stage = overrides.spine_limits();
    if package.source_package.is_some() {
        return Err(invalid(
            "package.source_package",
            "source_package is only selected with package export",
        ));
    }
    if package.file.is_some()
        && request
            .clause
            .as_ref()
            .is_some_and(|clause| clause.selection.frame.is_none())
    {
        return Err(RunCause::RequiresDirectory {
            member: "clause".to_owned(),
        });
    }
    if request.items.is_some() {
        return Err(invalid(
            "items",
            "running this member over a selected checked package is not implemented yet",
        ));
    }
    if request.verification_plan.is_some() {
        return plan::prepare(
            directory,
            request,
            package,
            dependent_bytes,
            overrides,
            cancel,
        );
    }
    if request.model_based_test.is_some() {
        return model_test::prepare(
            directory,
            request,
            package,
            dependent_bytes,
            overrides,
            cache,
            cancel,
        );
    }
    if let Some(clause) = &request.clause {
        return prepare_clause(
            directory,
            request,
            package,
            clause,
            dependent_bytes,
            overrides,
            cache,
            cancel,
        );
    }
    if let Some(member) = &request.tl_lowering {
        return prepare_lowering(
            directory,
            request,
            package,
            member,
            dependent_bytes,
            overrides,
            cancel,
        );
    }
    let Some(call) = &request.call else {
        return Err(invalid("call", "a package run names its call"));
    };
    let requirements = call
        .requirements
        .as_ref()
        .map(|value| super::requirements::read(value, "/call/requirements"))
        .transpose()?;
    let mut spine_call = super::read_call(call, request, overrides)?;
    let admitted = admit_cached(
        directory,
        request,
        package,
        dependent_bytes,
        call.snapshot.as_deref(),
        &stage,
        cache,
        cancel,
    )?;
    if let Some(bytes) = &admitted.snapshot {
        let limits = overrides.observation_limits().unwrap_or_default();
        let (snapshot_bytes, relationship_extents) =
            super::relationships::snapshot_document(bytes, call.relationships.as_ref())?;
        let observation =
            fsl_replay::spine::SuppliedObservation::from_document("snapshot", snapshot_bytes)
                .map_err(|error| invalid(&error.at, error.reason))?;
        spine_call.snapshot = Some(fsl_replay::spine::CallSnapshot {
            observation,
            limits,
            admission_limits: overrides.population_admission_limits(),
            relationship_selection: call.relationships.clone(),
            relationship_extents,
            relationship_navigation: admitted.relationship_navigation.clone(),
        });
    }
    let certification = CertificationPolicy::for_assurance_selections(
        super::analyze::read_certification_override(request.require_certified.clone())?,
        &admitted.package.lock().profile_selections,
    );
    Ok(PreparedPackageRun {
        deadline: None,
        package: admitted.package,
        package_bytes: admitted.package_bytes,
        dependencies: admitted.dependencies,
        identities: admitted.identities,
        equality: admitted.equality,
        budget: admitted.budget,
        definition_catalog: admitted.definition_catalog,
        packages: admitted.packages,
        model_limits: admitted.model_limits,
        read_limits: admitted.read_limits,
        emit_output_bytes: super::overrides::stated_emit(overrides)
            .unwrap_or_else(|| fsl_replay::spine::PackageEmissionLimits::default().output_bytes),
        work: Work::Call(Box::new(spine_call), requirements),
        certification,
        item_limits: super::overrides::item_limits(overrides),
        selection: admitted.selection,
        models: admitted.models,
        sources: admitted.sources,
    })
}

/// FR-1039: prepare an observation-based selection over the package handoff.
/// A frame over a lone file retains the strict package admission result
/// before reporting the unavailable alias table.
#[ix_trace_rs::string_edge]
#[implements("FR-1039-AC-19")]
fn prepare_clause(
    directory: &Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    clause: &wire::ClauseRun,
    dependent_bytes: usize,
    overrides: &super::RequestOverrides<'_>,
    cache: Option<&AdmissionCache>,
    cancel: &filament_exact::Cancel,
) -> Result<PreparedPackageRun> {
    use fsl_replay::spine::{ClauseSelectionPartsKind, SuppliedObservation};
    use fsl_replay_spine::spine::{read_clause_selection, ClauseRunSelection};

    if request.call.is_some() || request.tl_lowering.is_some() {
        return Err(invalid(
            "clause",
            "tl_lowering, call and clause are mutually exclusive",
        ));
    }
    let not_read = |member: &str| {
        invalid(
            member,
            "this clause run is not implemented over a selected checked package yet",
        )
    };
    let parts = clause
        .selection
        .into_parts()
        .map_err(|error| invalid(&error.at, error.reason))?;
    let frame = match &parts {
        ClauseSelectionPartsKind::Frame { operation, .. } => Some(operation.clone()),
        _ => None,
    };
    if frame.is_none()
        && !matches!(
            parts,
            ClauseSelectionPartsKind::Temporal { .. }
                | ClauseSelectionPartsKind::Clause(_)
                | ClauseSelectionPartsKind::Context { .. }
                | ClauseSelectionPartsKind::Function { .. }
        )
    {
        return Err(not_read("clause.selection"));
    }
    let function = match &parts {
        ClauseSelectionPartsKind::Function {
            name,
            arguments,
            snapshot,
        } => Some((name.clone(), arguments.clone(), snapshot.clone())),
        _ => None,
    };
    let value_limits = super::clause_value_limits(clause, overrides)?;
    // FR-312: as the source route, one source states the observation limits.
    let observation_override = overrides.observation_limits();
    if observation_override.is_some() && clause.observation_limits.is_some() {
        return Err(invalid(
            "observation_limits",
            "request member and an observation limit override were both supplied",
        ));
    }
    let observation_limits = match observation_override {
        Some(limits) => limits,
        None => {
            fsl_replay::spine::ObservationLimitsWire::resolve(clause.observation_limits.as_ref())
                .map_err(|error| invalid(&error.at, error.reason))?
        }
    };
    let stage = overrides.spine_limits();
    let bounds = route_bounds(fsl_replay_base::limits::default_value_limits(), cancel);
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    // Each observation file is read once, as the source route reads it, and the
    // progress ledger file beside them.
    let mut files: Vec<&str> = Vec::new();
    for file in clause.observations.values() {
        if !files.contains(&file.as_str()) {
            files.push(file);
        }
    }
    let observed = files.len();
    if let Some(ledger) = clause.selection.ledger_path() {
        files.push(ledger);
    }
    let admitted = admit_files(
        directory,
        request,
        package,
        dependent_bytes,
        &files,
        &stage,
        cache,
        cancel,
    )?;
    if let Some(operation) = frame.filter(|_| admitted.identities.is_none()) {
        return Err(unsupported_over_package(
            "/request/clause/selection",
            "frame-model-alias",
            &format!(
                "the frame of {operation} requires the model aliases carried by the package directory"
            ),
        ));
    }
    let mut observations = std::collections::BTreeMap::new();
    for (key, file) in &clause.observations {
        let index = files
            .iter()
            .position(|candidate| *candidate == file.as_str())
            .filter(|index| *index < observed)
            .ok_or_else(|| invalid("clause.observations", "an observation names no file"))?;
        let bytes = admitted
            .observations
            .get(index)
            .ok_or_else(|| invalid("clause.observations", "an observation file was not read"))?;
        let mut observation = SuppliedObservation::from_document(key, bytes.clone())
            .map_err(|error| invalid(&error.at, error.reason))?;
        observation.path = Some(file.clone());
        observations.insert(key.clone(), observation);
    }
    let bounds = route_bounds(fsl_replay_base::limits::default_value_limits(), cancel);
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let ledger = match clause.selection.ledger_path() {
        Some(_) => admitted
            .observations
            .get(observed)
            .map(|bytes| {
                fsl_replay_spine::spine::read_ledger(bytes, exec.bounds(), exec.storage().budget())
                    .map_err(|stop| route_exec_stop(&exec, stop))?
                    .map_err(|error| invalid(&error.at, error.reason))
            })
            .transpose()?,
        None => None,
    };
    let selection = read_clause_selection(parts, &observations, ledger, &exec).map_err(
        |error| match error {
            fsl_replay_spine::spine::ClauseReadError::Invalid(error) => {
                invalid(&error.at, error.reason)
            }
            fsl_replay_spine::spine::ClauseReadError::Stopped(record) => super::stopped(record),
            fsl_replay_spine::spine::ClauseReadError::KernelStop(stop) => {
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::KernelStop(stop)))
            }
        },
    )?;
    if let Some((name, arguments, key)) = function {
        return prepare_claim(
            ClaimParts {
                name,
                arguments,
                snapshot: observations
                    .get(&key)
                    .ok_or_else(|| invalid("snapshot", "the function claim names no snapshot"))?
                    .clone(),
                observation_limits,
                supplied: request.limits.supplied.unwrap_or_default(),
                value_limits,
                population_admission: overrides.population_admission_limits(),
            },
            admitted,
            overrides,
        );
    }
    // FR-106: the snapshot and invocation documents the selection names, as
    // `read_clause_run_request` collects them.
    let mut snapshots = std::collections::BTreeMap::new();
    let mut invocations = std::collections::BTreeMap::new();
    for observation in observations.into_values() {
        match observation.format.as_str() {
            "filament.state.snapshot/v1" => {
                snapshots.insert(observation.reference, observation.bytes);
            }
            "filament.state.invocation/v1" => {
                invocations.insert(observation.reference, observation.bytes);
            }
            _ => return Err(invalid("observation", "unsupported document format")),
        }
    }
    let state = match &selection {
        ClauseRunSelection::Clause(state) => Some((StateSelection::Clause(state.clone()), None)),
        ClauseRunSelection::ClauseWithPath {
            selection: state,
            snapshot_path,
        } => Some((StateSelection::Clause(state.clone()), snapshot_path.clone())),
        ClauseRunSelection::Frame {
            operation,
            invocation,
        } => Some((
            StateSelection::Frame {
                operation: operation.clone(),
                invocation: invocation.clone(),
            },
            None,
        )),
        _ => None,
    };
    if let Some((state, snapshot_path)) = state {
        let work = StateWork {
            selection: state,
            snapshot_path,
            run_selection: selection,
            snapshots,
            invocations,
            observation_limits,
            value_limits,
        };
        return Ok(PreparedPackageRun {
            deadline: None,
            package: admitted.package,
            package_bytes: admitted.package_bytes,
            dependencies: admitted.dependencies,
            identities: admitted.identities,
            equality: admitted.equality,
            budget: admitted.budget,
            definition_catalog: admitted.definition_catalog,
            packages: admitted.packages,
            model_limits: admitted.model_limits,
            read_limits: admitted.read_limits,
            emit_output_bytes: super::overrides::stated_emit(overrides).unwrap_or_else(|| {
                fsl_replay::spine::PackageEmissionLimits::default().output_bytes
            }),
            work: Work::State(Box::new(work)),
            // A clause run settles no proof.
            certification: CertificationPolicy::AdmitAny,
            item_limits: super::overrides::item_limits(overrides),
            selection: admitted.selection,
            models: admitted.models,
            sources: admitted.sources,
        });
    }
    if !matches!(
        selection,
        ClauseRunSelection::SampledTemporal { .. } | ClauseRunSelection::Temporal { .. }
    ) {
        return Err(not_read("clause.selection"));
    }
    let work = ClauseWork {
        snapshots,
        observation_limits,
        value_limits,
        selection,
        progress_capacity: stage.progress.covered_positions,
    };
    Ok(PreparedPackageRun {
        deadline: None,
        package: admitted.package,
        package_bytes: admitted.package_bytes,
        dependencies: admitted.dependencies,
        identities: admitted.identities,
        equality: admitted.equality,
        budget: admitted.budget,
        definition_catalog: admitted.definition_catalog,
        packages: admitted.packages,
        model_limits: admitted.model_limits,
        read_limits: admitted.read_limits,
        emit_output_bytes: super::overrides::stated_emit(overrides)
            .unwrap_or_else(|| fsl_replay::spine::PackageEmissionLimits::default().output_bytes),
        work: Work::Clause(Box::new(work)),
        // A clause or lowering run settles no proof.
        certification: CertificationPolicy::AdmitAny,
        item_limits: super::overrides::item_limits(overrides),
        selection: admitted.selection,
        models: admitted.models,
        sources: admitted.sources,
    })
}

struct ClauseInputs<'packages, 'sources> {
    packages: &'packages fsl_semantics::model::intake::ModelPackageInput,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    sources: &'sources [fsl_foundation::Source],
}

/// Run the clause of a prepared `clause` request over the package's own
/// nodes and evaluator.
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-67")]
fn execute_clause(
    bare: &fsl_package::BarePackage<'_>,
    inputs: ClauseInputs<'_, '_>,
    mut budget: fsl_eval::simulation::model::ReferenceExecution,
    work: ClauseWork,
    emit_output_bytes: u64,
    cancel: &filament_exact::Cancel,
) -> Result<RunResult> {
    let ClauseInputs {
        packages,
        model_limits,
        sources,
    } = inputs;
    let not_read = |reason: String| invalid("clause.selection", reason);
    let (name, trace, over, ledger) = match &work.selection {
        fsl_replay_spine::spine::ClauseRunSelection::SampledTemporal {
            name,
            trace,
            ledger,
        } => (name, trace, None, ledger),
        fsl_replay_spine::spine::ClauseRunSelection::Temporal {
            name,
            trace,
            over,
            ledger,
        } => (name, trace, Some(over), ledger),
        _ => return Err(not_read("this clause selection is not temporal".to_owned())),
    };
    let bounds = route_bounds(work.value_limits, cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let model = if matches!(trace, &fsl_replay_spine::spine::TraceInput::Timed { .. }) {
        fsl_eval::simulation::model::PackageModelInput::of_timed_trace(
            bare,
            packages,
            model_limits,
            ctx.bounds(),
            ctx.builder(),
        )
    } else {
        fsl_eval::simulation::model::PackageModelInput::of_bounded(
            bare,
            packages,
            model_limits,
            ctx.bounds(),
            ctx.builder(),
        )
    }
    .map_err(|refusal| package_model_failure(&ctx, "clause.selection", refusal))?;
    let native_join_budget = std::sync::Arc::new(
        fsl_eval::simulation::model::ReferenceExecution::new(ctx.bounds(), ctx.builder()),
    );
    let model = model.with_reference_budget(
        std::sync::Arc::clone(&native_join_budget),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let package = bare.package();
    let found = package_binding(package, name, &ctx)?
        .claim
        .as_ref()
        .map(|claim| {
            let (source_clause, _evaluator_clause) = model
                .temporal_run_clause_with_source(
                    claim,
                    filament_semantic_value::checking::CheckingLimits::default().nodes(),
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|refusal| clause_form_not_read(&ctx, refusal))?;
            Ok::<_, RunCause>((source_clause, claim.node().clone()))
        })
        .transpose()?;
    let report = match over {
        None => *fsl_replay_clause::spine::clause::run_package_sampled(
            &fsl_replay::spine::PackageSampledRequest {
                package: bare,
                sources,
                ledger: ledger.as_ref(),
                evaluator: bare.into(),
                progress_capacity: work.progress_capacity,
                name,
                clause: found.as_ref().map(|(clause, key)| (clause, key)),
                types: model.input().types,
                trace,
                authenticated: None,
                native_join_budget: Some(native_join_budget),
            },
            &mut ctx,
        )
        .map_err(|refusal| selection_not_read(&ctx, refusal))?,
        Some(over) => {
            let input = fsl_replay::PackageModelCheckInput::from(model.input());
            fsl_replay::spine::run_package_snapshots(&fsl_replay::spine::PackageSnapshotRequest {
                sources,
                progress_capacity: work.progress_capacity,
                package: bare,
                input: &input,
                name,
                clause: found.as_ref().map(|(clause, key)| (clause, key)),
                packages,
                model_limits,
                snapshots: &work.snapshots,
                observation_limits: work.observation_limits,
                accounting: work.value_limits,
                trace,
                over,
                ledger: ledger.as_ref(),
                emit: fsl_replay::spine::PackageEmissionLimits::default().emit(),
                cancel,
            })
            .map_err(|refusal| selection_not_read(&ctx, refusal))?
        }
    };
    let mut owner = output_owner();
    output::clause_report(
        report,
        &work.selection,
        &mut owner,
        work.value_limits,
        cancel,
    )
}

/// Run the state clause of a prepared `clause` request over the package's own
/// nodes and evaluator, and write the report the source route writes.
#[implements("FR-1039-AC-14")]
fn execute_state(
    bare: &fsl_package::BarePackage<'_>,
    inputs: ClauseInputs<'_, '_>,
    mut budget: fsl_eval::simulation::model::ReferenceExecution,
    work: StateWork,
    emit_output_bytes: u64,
    cancel: &filament_exact::Cancel,
) -> Result<RunResult> {
    let value_limits = work.value_limits;
    let StateSelection::Clause(selection) = &work.selection else {
        let bounds = route_bounds(value_limits, cancel);
        let ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let result = frame::execute(bare, inputs, ctx.builder(), value_limits, &work, cancel)?;
        let mut owner = output_owner();
        return output::clause_report(
            result,
            &work.run_selection,
            &mut owner,
            value_limits,
            cancel,
        );
    };
    let bounds = route_bounds(value_limits, cancel);
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let model = fsl_eval::simulation::model::PackageModelInput::of_bounded(
        bare,
        inputs.packages,
        inputs.model_limits,
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|refusal| package_model_failure(&ctx, "clause.selection", refusal))?
    .with_reference_budget(
        std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
            ctx.bounds(),
            ctx.builder(),
        )),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let input = fsl_replay::PackageModelCheckInput::from(model.input());
    let report = fsl_replay::spine::run_package_state_clause(
        &fsl_replay::spine::PackageStateClauseRequest {
            package: bare,
            input: &input,
            packages: inputs.packages,
            model_limits: inputs.model_limits,
            snapshots: &work.snapshots,
            invocations: &work.invocations,
            observation_limits: work.observation_limits,
            accounting: value_limits,
            selection,
            snapshot_path: work.snapshot_path.as_deref(),
            sources: inputs.sources,
            cancel,
        },
    )
    .map_err(|refusal| selection_not_read(&ctx, refusal))?;
    let mut owner = output_owner();
    output::clause_report(
        *report,
        &work.run_selection,
        &mut owner,
        value_limits,
        cancel,
    )
}

/// FR-1039, FR-267 "Run identity wire": the binding of a clause run of `name`
/// over the admitted `package`, as the source route writes it.
#[implements("FR-267-AC-42")]
fn package_binding(
    package: &filament_contract_model::CheckedPackageV2,
    name: &str,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<fsl_replay::spine::RunBinding> {
    fsl_replay::spine::RunBinding::of_admitted(package, name, ctx.bounds(), ctx.builder())
        .map_err(|stop| route_stop(ctx, stop))?
        .ok_or_else(|| RunCause::TlFault("an admitted clause node has a key".to_owned()))
}

#[implements("FR-531-AC-69")]
pub(super) fn clause_form_not_read(
    ctx: &fsl_eval::context::EvalContext<'_>,
    refusal: fsl_eval::simulation::model::PendingClauseForm,
) -> RunCause {
    use fsl_eval::simulation::model::PendingClauseForm;
    let error = match refusal {
        // A bound or an interruption met while reading the clause is the
        // route's stop, never a selection the package cannot read.
        PendingClauseForm::Read(fsl_package::BareClauseRefusal::Stopped(stop)) => {
            return route_stop(ctx, stop)
        }
        PendingClauseForm::Use(refusal) => {
            fsl_replay::ReferenceOutputError::UseForm(Box::new(refusal))
        }
        PendingClauseForm::ReferenceExecutionUnavailable => {
            fsl_replay::ReferenceOutputError::BudgetUnavailable
        }
        other => return invalid("clause.selection", other.to_string()),
    };
    let code = error.catalog_code();
    RunCause::AnalyzePackage {
        code: fsl_foundation::Code::from_code(code.code())
            .unwrap_or(fsl_foundation::Code::RuntimeInvariant),
        cause: Some(code.cause().to_owned()),
        pointer: Some(error.pointer().to_owned()),
        message: error.to_string(),
    }
}

#[implements("FR-531-AC-69", "FR-1039-AC-18")]
fn selection_not_read(
    ctx: &fsl_eval::context::EvalContext<'_>,
    refusal: fsl_replay::spine::PackageSelectionNotRead,
) -> RunCause {
    use fsl_replay::spine::PackageSelectionNotRead;
    match refusal {
        PackageSelectionNotRead::Stopped(stop) => super::ctx_stop_record(stop),
        PackageSelectionNotRead::Selection(located) => invalid(&located.at, located.reason),
        PackageSelectionNotRead::UnsupportedOperation { operation, reason } => {
            RunCause::AnalyzePackage {
                code: fsl_foundation::Code::UnknownRequiredFeature,
                cause: Some("unsupported-feature".to_owned()),
                pointer: Some("/request/clause/selection".to_owned()),
                message: format!(
                    "the package has no projection of the operation {operation}: {reason}"
                ),
            }
        }
        PackageSelectionNotRead::Run(refusal) => RunCause::SpineRun(refusal),
        PackageSelectionNotRead::Attribution(failure) => {
            let code = failure.reason.catalog_code();
            RunCause::AnalyzePackage {
                code: fsl_foundation::Code::from_code(code.code())
                    .unwrap_or(fsl_foundation::Code::RuntimeInvariant),
                cause: Some(code.cause().to_owned()),
                pointer: Some(failure.pointer),
                message: format!("package source attribution: {}", failure.reason),
            }
        }
    }
}

fn read_stop(exec: &fsl_foundation::exec::Exec<'_>, stop: filament_exact::Stop) -> RunCause {
    match exec.stop_record(stop) {
        Ok(record) => RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Stopped(record))),
        Err(_) => RunCause::TlFault("a stopped route reports a bounded stop".to_owned()),
    }
}

fn clause_read_failure(error: fsl_replay_spine::spine::ClauseReadError) -> RunCause {
    match error {
        fsl_replay_spine::spine::ClauseReadError::Invalid(error) => {
            invalid(&error.at, error.reason)
        }
        fsl_replay_spine::spine::ClauseReadError::Stopped(record) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Stopped(record)))
        }
        fsl_replay_spine::spine::ClauseReadError::KernelStop(stop) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::KernelStop(stop)))
        }
    }
}

/// FR-1039: prepare a `tl_lowering` request over a selected package. Its
/// member decodes as the source route decodes it; a `cross_evaluate` builds
/// states over the package's model world, so it needs the handoff's rows
/// and a `{file}` selection refuses it before any file is opened.
fn prepare_lowering(
    directory: &Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    member: &serde_json::Value,
    dependent_bytes: usize,
    overrides: &super::RequestOverrides<'_>,
    cancel: &filament_exact::Cancel,
) -> Result<PreparedPackageRun> {
    if request.call.is_some() || request.clause.is_some() {
        return Err(invalid(
            "tl_lowering",
            "tl_lowering, call and clause are mutually exclusive",
        ));
    }
    let lowering = super::tl::decode(member)?;
    if lowering.cross.is_some() && package.file.is_some() {
        return Err(RunCause::RequiresDirectory {
            member: "tl_lowering.cross_evaluate".to_owned(),
        });
    }
    let initial = match &lowering.cross {
        Some(super::tl::CrossEvaluate::Initial { initial, .. }) => Some(initial.as_str()),
        Some(super::tl::CrossEvaluate::Trace { .. }) | None => None,
    };
    let stage = overrides.spine_limits();
    let admitted = admit(
        directory,
        request,
        package,
        dependent_bytes,
        initial,
        &stage,
        cancel,
    )?;
    Ok(PreparedPackageRun {
        deadline: None,
        package: admitted.package,
        package_bytes: admitted.package_bytes,
        dependencies: admitted.dependencies,
        identities: admitted.identities,
        equality: admitted.equality,
        budget: admitted.budget,
        definition_catalog: admitted.definition_catalog,
        packages: admitted.packages,
        model_limits: admitted.model_limits,
        read_limits: admitted.read_limits,
        emit_output_bytes: super::overrides::stated_emit(overrides)
            .unwrap_or_else(|| fsl_replay::spine::PackageEmissionLimits::default().output_bytes),
        work: Work::Lowering(Box::new(LoweringWork {
            lowering,
            snapshot: admitted.snapshot,
            observation_limits: overrides.observation_limits().unwrap_or_default(),
            value_limits: overrides
                .value_limits_over(fsl_replay_base::limits::default_value_limits()),
        })),
        item_limits: super::overrides::item_limits(overrides),
        // A clause or lowering run settles no proof.
        certification: CertificationPolicy::AdmitAny,
        selection: admitted.selection,
        models: admitted.models,
        sources: admitted.sources,
    })
}

/// Package routes cannot restate choices already held by the package.
#[implements("FR-1039-AC-13")]
pub(super) fn validate_request(request: &wire::Request) -> Result<()> {
    // FR-767: a package carries its recorded law, so a request-selected law
    // beside it refuses first, naming `integer_division`.
    if request.integer_division.is_some() {
        return Err(invalid(
            "integer_division",
            "a package already records its integer-division law",
        ));
    }
    if request.program.is_some() {
        return Err(invalid(
            "program",
            "a program cannot be selected beside a package",
        ));
    }
    if !request.libraries.is_empty() {
        return Err(invalid(
            "libraries",
            "a package already holds its dependency selections",
        ));
    }
    if request.refinement_internals.is_some() {
        return Err(invalid(
            "refinement_internals",
            "a package is already compiled",
        ));
    }
    // FR-640: a package was compiled under its clock selections.
    if !request.clocks.is_empty() {
        return Err(invalid("clocks", "a package already records its clocks"));
    }
    Ok(())
}

/// Admit the selected V2 package and the source documents for its selected
/// domain packages, preserving file/directory handoff behavior.
pub(super) fn admit(
    directory: &Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    dependent_bytes: usize,
    snapshot: Option<&str>,
    stage: &fsl_replay::spine::SpineLimits,
    cancel: &filament_exact::Cancel,
) -> Result<AdmittedCommandPackage> {
    admit_cached(
        directory,
        request,
        package,
        dependent_bytes,
        snapshot,
        stage,
        None,
        cancel,
    )
}

/// [`admit`] reading the package once for every request that shares `cache`.
fn admit_cached(
    directory: &Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    dependent_bytes: usize,
    snapshot: Option<&str>,
    stage: &fsl_replay::spine::SpineLimits,
    cache: Option<&AdmissionCache>,
    cancel: &filament_exact::Cancel,
) -> Result<AdmittedCommandPackage> {
    let mut admitted = admit_files(
        directory,
        request,
        package,
        dependent_bytes,
        snapshot.as_slice(),
        stage,
        cache,
        cancel,
    )?;
    admitted.snapshot = admitted.observations.pop();
    Ok(admitted)
}

/// [`admit`] reading the observation files `files` beside the package, as the
/// source route reads the observations of a `clause` request: each file once,
/// counted against the same selected-file and byte ceilings.
#[implements("FR-255-AC-51", "FR-1039-AC-16")]
#[implements("FR-660-AC-10")]
pub(super) fn admit_files(
    directory: &Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    dependent_bytes: usize,
    files: &[&str],
    stage: &fsl_replay::spine::SpineLimits,
    cache: Option<&AdmissionCache>,
    cancel: &filament_exact::Cancel,
) -> Result<AdmittedCommandPackage> {
    admit_files_retaining_intake(
        directory,
        request,
        package,
        dependent_bytes,
        files,
        stage,
        cache,
        cancel,
    )
    .map(|(admitted, _)| admitted)
}

/// Keep the same cumulative file allowance for inputs selected by the checked declaration.
pub(super) fn admit_files_retaining_intake<'d>(
    directory: &'d Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    dependent_bytes: usize,
    files: &[&str],
    stage: &fsl_replay::spine::SpineLimits,
    cache: Option<&AdmissionCache>,
    cancel: &filament_exact::Cancel,
) -> Result<(AdmittedCommandPackage, super::Intake<'d>)> {
    let (core, budget, mut intake) = admit_core_cached(
        directory,
        request,
        package,
        dependent_bytes,
        files.len(),
        stage,
        cache,
        cancel,
    )?;
    let admitted = finish_admit_files(core, budget, &mut intake, request, files, stage)?;
    Ok((admitted, intake))
}

#[implements("FR-255-AC-51", "FR-1039-AC-16", "FR-660-AC-10")]
fn admit_core_cached<'d>(
    directory: &'d Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    dependent_bytes: usize,
    observations: usize,
    stage: &fsl_replay::spine::SpineLimits,
    cache: Option<&AdmissionCache>,
    cancel: &filament_exact::Cancel,
) -> Result<(
    AdmissionCore,
    fsl_eval::simulation::model::ReferenceExecution,
    super::Intake<'d>,
)> {
    super::poll_cancel(cancel)?;
    let cached = cache.and_then(AdmissionCache::get);
    let (core, budget, intake) = match cached {
        Some(core) => {
            let mut intake = super::intake_with_bytes(
                directory,
                FileCounts {
                    programs: 0,
                    models: 0,
                    observations,
                    extensions: 0,
                },
                dependent_bytes,
            )?
            .with_cancel(cancel);
            intake.remaining = core.remaining;
            let budget = run_join_budget(intake.bounds(), &stage.imports);
            (core, budget, intake)
        }
        None => {
            let (core, budget, intake) = admit_core(
                directory,
                request,
                package,
                dependent_bytes,
                observations,
                stage,
                cancel,
            )?;
            if let Some(cache) = cache {
                cache.put(&core);
            }
            (core, budget, intake)
        }
    };
    Ok((core, budget, intake))
}

fn finish_admit_files(
    core: AdmissionCore,
    budget: fsl_eval::simulation::model::ReferenceExecution,
    intake: &mut super::Intake<'_>,
    request: &wire::Request,
    files: &[&str],
    stage: &fsl_replay::spine::SpineLimits,
) -> Result<AdmittedCommandPackage> {
    let relationship_navigation = if let Some(selection) = request
        .call
        .as_ref()
        .and_then(|call| call.relationships.as_ref())
    {
        Some(super::relationships::validate_package_mappings(
            selection,
            core.package
                .selected_model_packages()
                .map(ToOwned::to_owned),
            &core.packages,
            intake,
        )?)
    } else {
        None
    };
    let observations = files
        .iter()
        .map(|file| intake.file(file, intake.remaining))
        .collect::<Result<Vec<_>>>()?;
    Ok(AdmittedCommandPackage {
        dependencies: core.dependencies,
        package: core.package,
        package_bytes: core.package_bytes,
        identities: core.identities,
        equality: core.equality,
        budget,
        definition_catalog: core.definition_catalog,
        packages: core.packages,
        model_limits: stage.model,
        read_limits: stage.imports,
        relationship_navigation,
        snapshot: None,
        observations,
        selection: core.selection,
        models: core.models,
        sources: core.sources,
    })
}

/// What one read of the selected package yields, apart from the observation
/// files a selection names and the budget its read charged.
#[derive(Clone)]
struct AdmissionCore {
    dependencies: Vec<fsl_package::DependencyArtifact>,
    package: filament_contract_model::CheckedPackageV2,
    package_bytes: Vec<u8>,
    identities: Option<fsl_package::ReadIdentityRows>,
    equality: Option<fsl_package::ReadEqualityRows>,
    definition_catalog: fsl_semantics::library::bundle::DefinitionCatalog,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    selection: serde_json::Value,
    models: Vec<fsl_foundation::Source>,
    sources: Vec<fsl_foundation::Source>,
    /// The intake bytes left after the package and its inputs were read.
    remaining: usize,
}

/// FR-1039-AC-16: the one admission of an items request's package, shared by
/// every selection that runs over it.
#[derive(Default)]
pub(super) struct AdmissionCache(std::cell::RefCell<Option<AdmissionCore>>);

impl AdmissionCache {
    fn get(&self) -> Option<AdmissionCore> {
        self.0.borrow().clone()
    }

    fn put(&self, core: &AdmissionCore) {
        *self.0.borrow_mut() = Some(core.clone());
    }
}

#[cfg(feature = "test-support")]
thread_local! {
    static ADMISSIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The package reads this thread has made, for tests that count them.
#[cfg(feature = "test-support")]
pub(super) fn admission_count() -> usize {
    ADMISSIONS.with(std::cell::Cell::get)
}

fn admit_core<'d>(
    directory: &'d Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    dependent_bytes: usize,
    observed: usize,
    stage: &fsl_replay::spine::SpineLimits,
    cancel: &filament_exact::Cancel,
) -> Result<(
    AdmissionCore,
    fsl_eval::simulation::model::ReferenceExecution,
    super::Intake<'d>,
)> {
    #[cfg(feature = "test-support")]
    ADMISSIONS.with(|count| count.set(count.get() + 1));
    // FR-1039: `equality` is a string admitted on the file form only, and
    // refuses before any selected file is opened.
    let equality_file = match &package.equality {
        None => None,
        Some(serde_json::Value::String(path)) => Some((path, beneath("package.equality", path)?)),
        Some(_) => return Err(invalid("package.equality", "must be a string")),
    };
    if equality_file.is_some() && package.directory.is_some() {
        return Err(invalid(
            "package.equality",
            "an equality file is selected beside a file, not beside a directory",
        ));
    }
    let (selection, handoff) = match (&package.file, &package.directory) {
        (Some(file), None) => (
            match &equality_file {
                Some((equality, _)) => serde_json::json!({ "file": file, "equality": equality }),
                None => serde_json::json!({ "file": file }),
            },
            Selected::File(beneath("package.file", file)?),
        ),
        (None, Some(handoff)) => (
            serde_json::json!({ "directory": handoff }),
            Selected::Directory(beneath("package.directory", handoff)?),
        ),
        _ => {
            return Err(invalid(
                "package",
                "expected exactly one of file and directory",
            ));
        }
    };
    let equality_file = equality_file.map(|(_, path)| path);
    if request
        .models
        .iter()
        .any(|model| !super::is_model_input_format(model))
    {
        return Err(RunCause::CompleteRunSelection(
            super::CompleteRunSelection::NativeModel,
        ));
    }
    let mut intake = super::intake_with_bytes(
        directory,
        FileCounts {
            programs: match handoff {
                Selected::File(_) => 1 + usize::from(equality_file.is_some()),
                Selected::Directory(_) => 2,
            },
            models: request.models.len(),
            observations: observed + request.sources.as_ref().map_or(0, Vec::len),
            extensions: request.extensions.len(),
        },
        dependent_bytes,
    )?
    .with_cancel(cancel);
    let package_path = match &handoff {
        Selected::File(file) => file.clone(),
        Selected::Directory(handoff) => format!("{handoff}/{PACKAGE_FILE}"),
    };
    if matches!(&handoff, Selected::File(_)) && !directory.join(&package_path).is_file() {
        return Err(invalid(
            "package",
            format!("no checked package is at {package_path}"),
        ));
    }
    let bytes = match &handoff {
        Selected::Directory(handoff) => {
            super::handoff::read_file(&mut intake, handoff, PACKAGE_FILE, false)?
        }
        Selected::File(_) => intake.file(&package_path, intake.remaining)?,
    };
    let package_bytes = bytes.clone();
    require_contract_version(&bytes)?;
    let documents = request
        .models
        .iter()
        .enumerate()
        .map(|(index, model)| intake.source(&model.source, &format!("models[{index}].source")))
        .collect::<Result<Vec<_>>>()?;
    let definition_catalog = super::extension_catalog(&request.extensions, &mut intake)?;
    let supplied = super::package_input_from_selected_models(&intake, &request.models, &documents)
        .map_err(|cause| match cause {
            RunCause::ClauseRequest { member, reason } => invalid(&member, reason),
            cause => cause,
        })?;
    let limits = stage.imports;
    let (admitted, identities, equality, budget, dependencies) = match &handoff {
        Selected::Directory(handoff) => {
            let loaded = super::handoff::admit(
                &mut intake,
                handoff,
                bytes,
                &supplied,
                &definition_catalog,
                limits,
            )
            .map_err(super::handoff::AdmissionFailure::for_run)?;
            (
                loaded.package,
                Some(loaded.identities),
                loaded.equality,
                loaded.budget,
                loaded.dependencies,
            )
        }
        Selected::File(_) => {
            let mut evidence = fsl_package::checked_package_evidence(
                &supplied,
                &std::collections::BTreeMap::new(),
            )
            .map_err(package_refusal)?;
            super::handoff::supply_extension_definitions(&mut evidence, &definition_catalog)
                .map_err(super::handoff::AdmissionFailure::for_run)?;
            let budget = run_join_budget(intake.bounds(), &stage.imports);
            let read = super::package_read_exec(intake.bounds(), limits);
            let admitted = fsl_package::admit_checked_package_with_catalog(
                &bytes,
                &evidence,
                &definition_catalog,
                limits,
                read.bounds(),
                read.storage().budget(),
            )
            .map_err(|refusal| {
                super::package_read_stopped(&refusal, &read)
                    .unwrap_or_else(|| package_refusal(refusal))
            })?;
            drop(read);
            for (index, identity) in supplied.keys().enumerate() {
                if !admitted
                    .selected_model_packages()
                    .any(|recorded| recorded == identity)
                {
                    return Err(invalid(
                        &format!("/request/models/{index}"),
                        format!("the package records no model selection {identity}"),
                    ));
                }
            }
            let equality = read_equality_file(
                directory,
                &mut intake,
                equality_file.as_deref(),
                &admitted,
                &budget,
            )?;
            (admitted, None, equality, budget, Vec::new())
        }
    };
    let sources = request
        .sources
        .as_deref()
        .unwrap_or_default()
        .iter()
        .enumerate()
        .map(|(index, selected)| {
            intake
                .source(selected, &format!("/request/sources/{index}"))
                .map(|source| source.source().clone())
        })
        .collect::<Result<Vec<_>>>()?;
    let core = AdmissionCore {
        dependencies,
        package: admitted,
        package_bytes,
        identities,
        equality,
        definition_catalog,
        packages: supplied,
        selection,
        models: documents
            .iter()
            .map(|document| document.source().clone())
            .collect(),
        sources,
        remaining: intake.remaining,
    };
    Ok((core, budget, intake))
}

/// The form of a `package` selection.
enum Selected {
    File(String),
    Directory(String),
}

/// FR-1039 "A package that cannot run": a document whose `contract_version`
/// is not the v2 contract is refused before the strict reader runs as
/// `unknown_wire`/`unsupported-wire` at `/request/package/contract_version`
/// (FR-1039-AC-3, never `invalid_package`).
#[ix_trace_rs::string_edge]
#[implements("FR-1039-AC-3")]
fn require_contract_version(bytes: &[u8]) -> Result<()> {
    #[derive(serde::Deserialize)]
    struct Contract {
        contract_version: Option<String>,
    }
    // A document that is not a JSON object is the strict reader's refusal.
    let Ok(Contract {
        contract_version: Some(version),
    }) = serde_json::from_slice::<Contract>(bytes)
    else {
        return Ok(());
    };
    if version == CONTRACT_VERSION {
        return Ok(());
    }
    Err(RunCause::AnalyzePackage {
        code: fsl_foundation::Code::UnknownWire,
        cause: Some("unsupported-wire".to_owned()),
        pointer: Some("/request/package/contract_version".to_owned()),
        message: format!(
            "unknown_wire/unsupported-wire at /request/package/contract_version: \
             {version} is not {CONTRACT_VERSION}"
        ),
    })
}

/// FR-1039: the equality rows of a `{file, equality}` selection, read through
/// `ReadEqualityRows::read` against the admitted package as a handoff's
/// `equality.json` is. A `{file}` selection with no `equality` over a package
/// that holds an equality application refuses `invalid_package/missing-file`,
/// and one over a package with none carries no rows.
#[implements("FR-1039-AC-5")]
fn read_equality_file(
    directory: &Path,
    intake: &mut super::Intake<'_>,
    equality: Option<&str>,
    package: &filament_contract_model::CheckedPackageV2,
    join: &fsl_eval::simulation::model::ReferenceExecution,
) -> Result<Option<fsl_package::ReadEqualityRows>> {
    let Some(path) = equality else {
        if package
            .checked_term_data()
            .is_some_and(|data| !data.equality_decisions.is_empty())
        {
            return Err(RunCause::AnalyzePackage {
                code: fsl_foundation::Code::InvalidPackage,
                cause: Some("missing-file".to_owned()),
                pointer: Some("/request/package/equality".to_owned()),
                message: "invalid_package/missing-file at /request/package/equality: the package \
                          holds an equality application and the selection names no equality file"
                    .to_owned(),
            });
        }
        return Ok(None);
    };
    if !directory.join(path).is_file() {
        return Err(invalid(
            "package.equality",
            format!("no equality file is at {path}"),
        ));
    }
    let bytes = intake
        .file(path, intake.remaining)
        .map_err(|cause| equality_read_failure(path, cause))?;
    match fsl_package::ReadEqualityRows::read(&bytes, package, join.bounds(), join.storage()) {
        Ok(rows) => Ok(Some(rows)),
        Err(fsl_package::EqualityFileRefusal::Stopped(stop)) => Err(super::native_join_stop(stop)),
        Err(refusal) => {
            let variant = match &refusal {
                fsl_package::EqualityFileRefusal::Malformed { .. } => "Malformed",
                fsl_package::EqualityFileRefusal::Format(_) => "Format",
                fsl_package::EqualityFileRefusal::Unjoined { .. } => "Unjoined",
                fsl_package::EqualityFileRefusal::Stopped(_) => unreachable!(),
            };
            Err(RunCause::AnalyzePackage {
                code: fsl_foundation::Code::InvalidPackage,
                cause: Some("refused-file".to_owned()),
                pointer: Some("/request/package/equality".to_owned()),
                message: format!(
                    "invalid_package/refused-file at /request/package/equality: {path}: \
                     {variant}: {refusal}"
                ),
            })
        }
    }
}

fn equality_read_failure(path: &str, cause: RunCause) -> RunCause {
    match &cause {
        RunCause::Limit(_) | RunCause::InputCancelled { .. } => cause,
        RunCause::SpineRun(refusal) if refusal.cancel_cause().is_some() => cause,
        _ => invalid(
            "package.equality",
            format!("the equality file at {path} cannot be read"),
        ),
    }
}

/// The identity rows a package run joins: a handoff's own, or, for a `{file}`
/// selection with none, the selected-model admission of the package's declared
/// models, so bare projection sees the same authenticated declaration
/// identities as the source route. The admission's original typed refusal
/// propagates before any projection row is built.
fn selected_identities(
    package: &filament_contract_model::CheckedPackageV2,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    identities: Option<fsl_package::ReadIdentityRows>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<fsl_package::ReadIdentityRows> {
    if let Some(identities) = identities {
        return Ok(identities);
    }
    let selections: Vec<_> = package
        .selected_model_packages()
        .map(|identity| fsl_foundation::selection::ModelSelection {
            alias: identity.to_owned(),
            identity: identity.to_owned(),
            span: fsl_foundation::Span { start: 0, end: 0 },
            identity_span: fsl_foundation::Span { start: 0, end: 0 },
        })
        .collect();
    let selected = fsl_semantics::model::intake::admit_unit(
        &selections,
        packages,
        model_limits,
        bounds,
        storage,
    )
    .map_err(|refusal| RunCause::UnitIntake(Box::new(refusal)))?;
    Ok(fsl_package::ReadIdentityRows::of_rows(
        package,
        selected.exact_declaration_rows().to_vec(),
        selected.exact_field_rows().to_vec(),
        Vec::new(),
        Vec::new(),
    ))
}

/// Run a prepared package call (FR-945): build the bare package over the
/// admitted bytes and its witness rows, call the function and render the
/// result as the source route renders it.
pub(super) fn execute(mut prepared: PreparedPackageRun) -> Result<RunResult> {
    let deadline = prepared.deadline.take().expect("the split route owns its intake deadline");
    deadline.run(|deadline| {
        super::poll_cancel(deadline.cancel())?;
        super::publish_run_result(execute_inner(prepared, None, deadline.cancel()), deadline)
    })
}

pub(super) fn execute_with_settle(
    prepared: PreparedPackageRun,
    settle: &super::settle::Settle<'_, '_>,
) -> Result<RunResult> {
    execute_inner(prepared, Some(settle), settle.cancel)
}

#[ix_trace_rs::string_edge]
#[implements("FR-945-AC-1")]
#[implements("FR-1039-AC-20")]
#[implements("FR-1051-AC-43")]
fn execute_inner(
    prepared: PreparedPackageRun,
    settle: Option<&super::settle::Settle<'_, '_>>,
    execution_cancel: &filament_exact::Cancel,
) -> Result<RunResult> {
    let PreparedPackageRun {
        package,
        package_bytes,
        identities,
        equality,
        mut budget,
        definition_catalog,
        dependencies,
        packages,
        model_limits,
        read_limits,
        emit_output_bytes,
        work,
        certification,
        item_limits,
        selection,
        models,
        sources,
        ..
    } = prepared;
    let bounds = route_bounds(fsl_replay_base::limits::default_value_limits(), execution_cancel);
    let mut route_ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let identities = selected_identities(
        &package,
        &packages,
        model_limits,
        identities,
        route_ctx.bounds(),
        route_ctx.builder(),
    )?;
    let bare = fsl_package::BarePackage::new(&package)
        .with_canonical_bytes(&package_bytes)
        .with_dependency_artifacts(&dependencies, budget.bounds(), budget.storage())
        .and_then(|package| {
            package
                .with_supply(
                    fsl_package::BareSupply {
                        identities: &identities,
                        equality: equality.as_ref(),
                    },
                    budget.bounds(),
                    budget.storage(),
                )
                .map_err(fsl_package_base::DependencyJoinRefusal::from)
        })
        .map_err(super::analyze::dependency_join_cause)?;
    let mut claim_selection = None;
    let (call, requirements) = match work {
        Work::Plan(work) => {
            let identity_bytes = identities
                .to_bytes(bare.package(), budget.bounds(), budget.storage())
                .map_err(|original| match original {
                    fsl_package::IdentityFileRefusal::Stopped(stop) => {
                        super::native_join_stop(stop)
                    }
                    fsl_package::IdentityFileRefusal::Rows(rows) => rows
                        .stop()
                        .cloned()
                        .map(super::native_join_stop)
                        .unwrap_or_else(|| {
                            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(
                                filament_semantic_value::catalog::InternalFault::new(
                                    "package-plan",
                                    "admitted-identity-witness-is-encodable",
                                )
                                .with_named(vec![("source", format!("{rows:?}"))]),
                            )))
                        }),
                    other => RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "package-plan",
                            "admitted-identity-witness-is-encodable",
                        )
                        .with_named(vec![("source", format!("{other:?}"))]),
                    ))),
                })?;
            let equality_bytes = equality
                .as_ref()
                .map(|rows| rows.to_bytes(bare.package(), budget.bounds(), budget.storage()))
                .transpose()
                .map_err(|original| match original {
                    fsl_package::EqualityFileRefusal::Stopped(stop) => {
                        super::native_join_stop(stop)
                    }
                    other => RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "package-plan",
                            "admitted-equality-witness-is-encodable",
                        )
                        .with_named(vec![("source", format!("{other:?}"))]),
                    ))),
                })?;
            let settle = settle.ok_or(RunCause::AnalyzeFault)?;
            let mut result = plan::execute(
                &bare,
                &package_bytes,
                fsl_replay::HandoffSupply {
                    dependencies: &dependencies,
                    identities: &identity_bytes,
                    equality: equality_bytes.as_deref(),
                    definition_catalog: &definition_catalog,
                },
                &packages,
                budget,
                item_limits,
                certification,
                *work,
                settle,
            )?;
            result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
            return Ok(result);
        }
        Work::ModelTest(work) => {
            let mut result = model_test::execute(
                &bare,
                &packages,
                model_limits,
                budget,
                *work,
                execution_cancel,
            )?;
            result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
            return Ok(result);
        }
        Work::Call(call, requirements) => (*call, requirements),
        Work::Claim(work) => {
            let claim_bounds = route_bounds(
                fsl_replay_base::limits::default_value_limits(),
                execution_cancel,
            );
            let claim_context = fsl_replay_spine::route::route_ctx(
                &claim_bounds,
                filament_eval::StorageLimits::default(),
            );
            if let Some(report) = fsl_replay_clause::spine::clause::package_function_claim_refusal(
                &bare,
                &work.call.function,
                &claim_context,
            ) {
                let mut owner = output_owner();
                let mut result = output::clause_report(
                    *report,
                    &work.selection,
                    &mut owner,
                    fsl_replay_base::limits::default_value_limits(),
                    execution_cancel,
                )?;
                result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
                return Ok(result);
            }
            claim_selection = Some(work.selection);
            (work.call, None)
        }
        Work::State(work) => {
            let mut result = execute_state(
                &bare,
                ClauseInputs {
                    packages: &packages,
                    model_limits,
                    sources: &sources,
                },
                budget,
                *work,
                emit_output_bytes,
                execution_cancel,
            )?;
            result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
            return Ok(result);
        }
        Work::Clause(work) => {
            let mut result = execute_clause(
                &bare,
                ClauseInputs {
                    packages: &packages,
                    model_limits,
                    sources: &sources,
                },
                budget,
                *work,
                emit_output_bytes,
                execution_cancel,
            )?;
            result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
            return Ok(result);
        }
        Work::Lowering(work) => {
            let LoweringWork {
                lowering,
                snapshot,
                observation_limits,
                value_limits,
            } = *work;
            let mut package_run = super::tl::PackageRun {
                context: &mut route_ctx,
                sources: &sources,
                packages: &packages,
                model_limits,
                snapshot: snapshot.as_deref(),
                value_limits,
                observation_limits,
                cancel: execution_cancel,
            };
            let lowered = super::tl::lower_over_package(&bare, &lowering, &mut package_run)?;
            drop(package_run);
            let mut result = match lowered {
                super::tl::PackageLowered::Record(record) => RunResult {
                    exit_code: record.exit_code,
                    value: super::NativeResult::lowering_document(&super::tl::document(
                        record.record,
                    ))
                    .map_err(super::RunCause::Output)?,
                    outcome: None,
                    requirements: None,
                    sources: crate::Sources::default(),
                },
                // The source route's clause report for the same stop.
                super::tl::PackageLowered::Reported(mut reported) => {
                    // The report is written after the clause has stopped, so it
                    // runs under the published limits, not the reached bound.
                    let binding_bounds = route_bounds(
                        fsl_replay_base::limits::default_value_limits(),
                        execution_cancel,
                    );
                    let binding_context = fsl_replay_spine::route::route_ctx(
                        &binding_bounds,
                        filament_eval::StorageLimits::default(),
                    );
                    reported.report.binding = Some(Box::new(package_binding(
                        bare.package(),
                        &reported.selection.clause_name(),
                        &binding_context,
                    )?));
                    let mut owner = output_owner();
                    output::clause_report(
                        *reported.report,
                        &reported.selection,
                        &mut owner,
                        fsl_replay_base::limits::default_value_limits(),
                        execution_cancel,
                    )?
                }
            };
            result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
            return Ok(result);
        }
    };
    // FR-961-AC-5: a caller's held interruption stops the call before it is
    // evaluated; only its items are settled, from the admitted package.
    if let (Some(requirements), Some(settle)) = (&requirements, settle) {
        if let Some(cause) = settle.stopped {
            let settled = settle_value_call(
                ValueCall {
                    bare: &bare,
                    bytes: &package_bytes,
                    dependencies: &dependencies,
                    identities: &identities,
                    packages: &packages,
                    function: &call.function,
                    requirements,
                    settle,
                    certification,
                    limits: item_limits,
                    budget,
                    read_limits,
                    definition_catalog: &definition_catalog,
                    bounds: route_ctx.bounds(),
                    storage: route_ctx.builder(),
                    cancel: execution_cancel,
                },
                &route_ctx,
            )?;
            return Err(output::stopped_call_publication(settled, cause));
        }
    }
    let output_bounds = route_bounds(call.accounting, execution_cancel);
    let output_ctx = fsl_replay_spine::route::route_ctx(&output_bounds, call.storage);
    let output_exec = output_ctx.route();
    let (objects, snapshot_views, admission_usage) = if let Some(snapshot) = &call.snapshot {
        let provision = std::collections::BTreeMap::from([(
            snapshot.observation.reference.clone(),
            snapshot.observation.bytes.clone(),
        )]);
        let admitted = bare.admit_call_snapshot_with_provenance(
            fsl_package::ModelDocuments {
                packages: &packages,
                limits: model_limits,
            },
            fsl_package::SnapshotProvision {
                snapshots: &provision,
                selected: &snapshot.observation.reference,
                limits: snapshot.limits,
            },
            route_ctx.bounds(),
            route_ctx.builder(),
        );
        // The source route writes a function claim's snapshot refusal as the
        // clause report's `SnapshotAdmission`.
        let admitted = match (admitted, claim_selection.as_ref()) {
            (Err(failure), Some(claim)) => {
                let report = fsl_replay::spine::package_function_claim_snapshot_refusal(
                    failure,
                    snapshot.observation.reference.clone(),
                    snapshot.observation.path.clone(),
                    bare.package(),
                );
                let mut owner = output_owner();
                let mut result = output::clause_report(
                    *report,
                    claim,
                    &mut owner,
                    fsl_replay_base::limits::default_value_limits(),
                    execution_cancel,
                )?;
                result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
                return Ok(result);
            }
            (admitted, _) => admitted,
        };
        admitted
            .map(|(objects, usage, views)| (objects, Some(views), usage))
            .map_err(|failure| {
                use fsl_semantics::model::observation::AdmissionFailure;
                match failure {
                    AdmissionFailure::Refused(record) => {
                        if record.catalog.cause() == "wrong-role-mapping" {
                            if let (Some(navigation), Some(extents)) = (
                                snapshot.relationship_navigation.as_ref(),
                                snapshot.relationship_extents.as_ref(),
                            ) {
                                if let Some(relationship) = record.fields.get("relationship") {
                                    if !navigation.contains(relationship) {
                                        if let Some(member) =
                                            fsl_replay::spine::snapshot_relationship_member(
                                                Some(extents),
                                                relationship,
                                            )
                                        {
                                            return RunCause::SpineRun(Box::new(
                                            fsl_replay::spine::RunRefusal::RelationshipRequest {
                                                member,
                                            },
                                        ));
                                        }
                                    }
                                }
                            }
                        }
                        RunCause::SpineRun(Box::new(
                            fsl_replay::spine::RunRefusal::ObjectEnvironment(record),
                        ))
                    }
                    AdmissionFailure::Incomplete(record) => RunCause::SpineRun(Box::new(
                        fsl_replay::spine::RunRefusal::ObjectEnvironment(record),
                    )),
                    AdmissionFailure::Fault(fault) => {
                        RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(fault)))
                    }
                    AdmissionFailure::Stopped(stop) => route_stop(&route_ctx, stop),
                    AdmissionFailure::Recorded(record) => super::ctx_stop_record(record),
                }
            })?
    } else {
        (
            fsl_semantics::model::object_environment::ObjectEnvironment::default(),
            None,
            fsl_semantics::model::observation::AdmissionUsage::default(),
        )
    };
    if let Some(snapshot) = call.snapshot.as_ref() {
        if let Some(selection_value) = snapshot.relationship_selection.as_ref() {
            if let Some(navigation) = snapshot.relationship_navigation.as_ref() {
                if let Some(member) = fsl_replay::spine::unknown_snapshot_relationship(
                    snapshot.relationship_extents.as_ref(),
                    navigation,
                ) {
                    return Err(RunCause::SpineRun(Box::new(
                        fsl_replay::spine::RunRefusal::RelationshipRequest { member },
                    )));
                }
            }
            let relationship_selection =
                fsl_replay::spine::RelationshipSelection::read(selection_value)
                    .map_err(|error| invalid(&error.at, error.reason))?;
            if let Some(member) = fsl_replay::spine::invalid_snapshot_relationship_identity(
                snapshot.relationship_extents.as_ref(),
                &relationship_selection,
            ) {
                return Err(RunCause::SpineRun(Box::new(
                    fsl_replay::spine::RunRefusal::RelationshipRequest { member },
                )));
            }
            let producer = relationship_selection.producer().clone();
            let package_document: serde_json::Value = serde_json::from_slice(&package_bytes)
                .map_err(|_| {
                    RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "relationship-admission",
                            "admitted-package-bytes-are-json",
                        ),
                    )))
                })?;
            let digest = filament_canonical::sha256(
                &package_document,
                filament_canonical::Limits::new(u64::MAX),
            )
            .map_err(|_| {
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "relationship-admission",
                        "admitted-package-canonical-digest-is-available",
                    ),
                )))
            })?;
            let package_selection = fsl_replay::spine::relationship_package_selection(
                package.name().to_owned(),
                *digest.as_bytes(),
            );
            let admission = relationship_selection.admit(
                package_selection,
                snapshot.relationship_extents.as_ref(),
                &objects,
            );
            if let Some(outcome) =
                fsl_replay::spine::relationship_call_outcome(admission, &producer)
            {
                let mut result = output::spine_run_result_for_package(
                    output_exec,
                    &selection,
                    &call.function,
                    outcome,
                    Some(output_owner()),
                )?;
                result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
                return Ok(result);
            }
        }
    }
    let views = match &snapshot_views {
        Some(views) => fsl_replay::spine::PackageViews::Snapshot(views),
        None => fsl_replay::spine::PackageViews::Domain(fsl_replay::spine::DomainPackages {
            packages: &packages,
            limits: model_limits,
        }),
    };
    let called = fsl_replay::spine::run_package(fsl_replay::spine::PackageRun {
        strict_value_forms: true,
        sources: &sources,
        ..fsl_replay::spine::PackageRun::new(&bare, &call, &objects, views, execution_cancel)
    });
    if let Some(claim) = claim_selection {
        let report = fsl_replay::spine::package_function_claim_report(
            called,
            admission_usage,
            bare.package(),
        );
        let mut owner = output_owner();
        let mut result = output::clause_report(
            *report,
            &claim,
            &mut owner,
            fsl_replay_base::limits::default_value_limits(),
            execution_cancel,
        )?;
        result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
        return Ok(result);
    }
    let outcome = called
        .outcome
        .map_err(|refusal| RunCause::SpineRun(Box::new(*refusal)))?;
    let settled = if let Some(requirements) = &requirements {
        let settle = settle.ok_or_else(|| {
            invalid(
                "call.requirements",
                "prepared requirement settlement needs the run registry",
            )
        })?;
        Some(settle_value_call(
            ValueCall {
                bare: &bare,
                bytes: &package_bytes,
                dependencies: &dependencies,
                identities: &identities,
                packages: &packages,
                function: &call.function,
                requirements,
                settle,
                certification,
                limits: item_limits,
                budget,
                read_limits,
                definition_catalog: &definition_catalog,
                bounds: route_ctx.bounds(),
                storage: route_ctx.builder(),
                cancel: execution_cancel,
            },
            &route_ctx,
        )?)
    } else {
        None
    };
    let mut result = output::spine_run_result_for_package_with_items(
        output_exec,
        &selection,
        &call.function,
        outcome,
        settled,
        Some(output_owner()),
    )?;
    result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
    Ok(result)
}

struct ValueCall<'a, 'n> {
    bare: &'a fsl_package::BarePackage<'a>,
    bytes: &'a [u8],
    dependencies: &'a [fsl_package::DependencyArtifact],
    identities: &'a fsl_package::ReadIdentityRows,
    packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    function: &'a str,
    requirements: &'a super::requirements::Requirements,
    settle: &'a super::settle::Settle<'n, 'a>,
    certification: CertificationPolicy,
    limits: fsl_analyze::analyze::AnalyzeLimits,
    budget: fsl_eval::simulation::model::ReferenceExecution,
    read_limits: fsl_package_base::V2ReadLimits,
    definition_catalog: &'a fsl_semantics::library::bundle::DefinitionCatalog,
    bounds: &'a filament_exact::Bounds,
    storage: &'a filament_exact::StorageBudget,
    cancel: &'a filament_exact::Cancel,
}

fn settle_value_call(
    ValueCall {
        bare,
        bytes,
        dependencies,
        identities,
        packages,
        function,
        requirements,
        settle,
        certification,
        limits,
        budget,
        read_limits,
        definition_catalog,
        bounds,
        storage,
        cancel,
    }: ValueCall<'_, '_>,
    context: &fsl_eval::context::EvalContext<'_>,
) -> Result<fsl_analyze::analyze::document::SettledRun> {
    use fsl_analyze::analyze::document::{PackageRun, SubjectSelection};
    let identity_limits = filament_semantic_value::identity_limits::IdentityLimits {
        input_bytes: limits
            .engines
            .get(fsl_foundation::Setting::IdentityInputBytes)
            .unwrap_or_else(|| {
                fsl_foundation::Setting::IdentityInputBytes
                    .default_bound()
                    .expect("published identity bound")
            }),
    };
    let mut graph = fsl_analyze::analyze::DocumentGraphs::of_bytes(
        bytes,
        identity_limits,
        context.bounds(),
        context.builder(),
    )
    .map_err(|error| match error {
        fsl_package_base::wire_id::BoundedWireGraphError::Stop(stop) => {
            super::ctx_stop(context, stop)
        }
        fsl_package_base::wire_id::BoundedWireGraphError::Graph(_) => RunCause::AnalyzeFault,
    })?;
    let resolved = super::settle::resolve_held_claims_in(&graph, requirements, context)?;
    let super::settle::ValueCallItems { items, selections } = super::settle::value_call_items(
        bare,
        &mut graph,
        function,
        resolved.as_ref(),
        requirements,
        context,
    )?;
    if let Some(stopped) = settle.stopped_call(&items, function, &limits) {
        return stopped;
    }
    let documents = fsl_semantics::model::observation::DocumentProvision::new();
    let subject = SubjectSelection::default_over(&documents);
    let identity_bytes = identities
        .to_bytes(bare.package(), bounds, storage)
        .map_err(|refusal| match refusal {
            fsl_package::IdentityFileRefusal::Stopped(stop) => route_stop(context, stop),
            fsl_package::IdentityFileRefusal::Rows(rows) => rows
                .stop()
                .cloned()
                .map(|stop| route_stop(context, stop))
                .unwrap_or(RunCause::AnalyzeFault),
            _ => RunCause::AnalyzeFault,
        })?;
    fsl_analyze::analyze::document::settle_package_call_with_checkpoint(
        PackageRun {
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            package: bare,
            package_bytes: bytes,
            supply: fsl_replay::HandoffSupply {
                dependencies,
                identities: &identity_bytes,
                equality: None,
                definition_catalog,
            },
            binding: subject.binding(packages, &documents),
            subject,
            items: Some(&selections),
            engines: settle.engines,
            limits,
            certification,
            invocation: None,
            source_observation: None,
        },
        function,
        &items,
        &mut *settle.negotiator(),
        settle.cancel,
        &|index| settle.checkpoint(index),
    )
    .map_err(super::settle::package_settlement_cause)
}

/// One `value_invariants` item prepared over a selected package (FR-652,
/// FR-940): the admitted package with its supply, and the item's own request.
pub(super) struct PreparedValueInvariants {
    package: filament_contract_model::CheckedPackageV2,
    dependencies: Vec<fsl_package::DependencyArtifact>,
    identities: Option<fsl_package::ReadIdentityRows>,
    equality: Option<fsl_package::ReadEqualityRows>,
    budget: fsl_eval::simulation::model::ReferenceExecution,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    request: fsl_replay::spine::ValueInvariantsBatchRequest,
    /// The originating request's resolved E4 output byte ceiling.
    emit_output_bytes: u64,
}

/// FR-652, FR-940: read the snapshot and optional invocation documents a
/// `value_invariants` selection names beside the selected package, as the
/// source route reads them beside a program, and admit the package.
///
/// # Errors
///
/// The ordinary package admission and observation refusals; a selection that
/// names no observation key.
#[ix_trace_rs::string_edge]
pub(super) fn prepare_value_invariants(
    directory: &Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    dependent_bytes: usize,
    overrides: &super::RequestOverrides<'_>,
    input: &super::items::ValueInvariantInput<'_>,
    cancel: &filament_exact::Cancel,
) -> Result<PreparedValueInvariants> {
    validate_request(request)?;
    if package.source_package.is_some() {
        return Err(invalid(
            "package.source_package",
            "source_package is only selected with package export",
        ));
    }
    let stage = overrides.spine_limits();
    let observation_files: std::collections::BTreeMap<String, String> =
        super::items::read_shallow(input.observations)?;
    let requested: Option<fsl_replay::spine::ObservationLimitsWire> = input
        .observation_limits
        .map(super::items::read_shallow)
        .transpose()?;
    let observation_limits = match overrides.observation_limits() {
        Some(_) if requested.is_some() => {
            return Err(invalid(
                "observation_limits",
                "request member and an observation limit override were both supplied",
            ));
        }
        Some(limits) => limits,
        None => fsl_replay::spine::ObservationLimitsWire::resolve(requested.as_ref())
            .map_err(|error| invalid(&error.at, error.reason))?,
    };
    let mut files: Vec<&str> = Vec::new();
    for file in observation_files.values() {
        if !files.contains(&file.as_str()) {
            files.push(file);
        }
    }
    let admitted = admit_files(
        directory,
        request,
        package,
        dependent_bytes,
        &files,
        &stage,
        None,
        cancel,
    )?;
    let mut observations = std::collections::BTreeMap::new();
    for (key, file) in &observation_files {
        let bytes = files
            .iter()
            .position(|candidate| *candidate == file.as_str())
            .and_then(|index| admitted.observations.get(index))
            .ok_or_else(|| invalid("items.observations", "an observation file was not read"))?;
        let mut observation =
            fsl_replay::spine::SuppliedObservation::from_document(key, bytes.clone())
                .map_err(|error| invalid(&error.at, error.reason))?;
        observation.path = Some(file.clone());
        observations.insert(key.clone(), observation);
    }
    let reference = |member: &str| {
        let key = input
            .selection
            .get(member)
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| invalid(member, "expected an observation key"))?;
        observations
            .get(key)
            .map(|observation| observation.reference.clone())
            .ok_or_else(|| invalid(key, "observation key is not present"))
    };
    let snapshot = reference("snapshot")?;
    let invocation = input
        .selection
        .get("invocation")
        .map(|_| reference("invocation"))
        .transpose()?;
    let mut snapshots = std::collections::BTreeMap::new();
    let mut invocations = std::collections::BTreeMap::new();
    for observation in observations.into_values() {
        match observation.format.as_str() {
            "filament.state.snapshot/v1" => {
                snapshots.insert(observation.reference, observation.bytes);
            }
            "filament.state.invocation/v1" => {
                invocations.insert(observation.reference, observation.bytes);
            }
            _ => return Err(invalid("observation", "unsupported document format")),
        }
    }
    Ok(PreparedValueInvariants {
        package: admitted.package,
        dependencies: admitted.dependencies,
        identities: admitted.identities,
        equality: admitted.equality,
        budget: admitted.budget,
        packages: admitted.packages,
        model_limits: admitted.model_limits,
        request: fsl_replay::spine::ValueInvariantsBatchRequest {
            snapshots,
            invocations,
            snapshot,
            invocation,
            observation_limits,
            accounting: overrides
                .value_limits_over(fsl_replay_base::limits::default_value_limits()),
            cancel: cancel.clone(),
        },
        emit_output_bytes: super::overrides::stated_emit(overrides)
            .unwrap_or_else(|| fsl_replay::spine::PackageEmissionLimits::default().output_bytes),
    })
}

/// FR-652, FR-940: run a prepared `value_invariants` item over the package's
/// own admitted facts. The admission and accounting are the source route's own
/// ([`fsl_replay_clause::spine::clause::run_value_invariants`]); only the invariant bodies'
/// evaluator is the package's, and the funded read of its invariant table
/// continues the one native ledger the package's admission started.
///
/// The outer error stops the request; the inner one is this item's refusal.
///
/// # Errors
///
/// A package whose model input or identity supply did not read.
pub(super) fn execute_value_invariants(
    prepared: PreparedValueInvariants,
) -> Result<(
    std::result::Result<
        fsl_replay::spine::ValueInvariantsBatchOutcome,
        fsl_replay::spine::ValueInvariantsBatchFailure,
    >,
    filament_contract_model::ContractSourceV1,
)> {
    let PreparedValueInvariants {
        package,
        dependencies,
        identities,
        equality,
        mut budget,
        packages,
        model_limits,
        request,
        emit_output_bytes,
    } = prepared;
    let bounds = route_bounds(request.accounting, &request.cancel);
    let route_ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let identities = selected_identities(
        &package,
        &packages,
        model_limits,
        identities,
        route_ctx.bounds(),
        route_ctx.builder(),
    )?;
    let bare = fsl_package::BarePackage::new(&package)
        .with_dependency_artifacts(&dependencies, budget.bounds(), budget.storage())
        .and_then(|package| {
            package
                .with_supply(
                    fsl_package::BareSupply {
                        identities: &identities,
                        equality: equality.as_ref(),
                    },
                    budget.bounds(),
                    budget.storage(),
                )
                .map_err(fsl_package_base::DependencyJoinRefusal::from)
        })
        .map_err(super::analyze::dependency_join_cause)?;
    let mut output_owner = output_owner();
    let result = fsl_replay::spine::run_bare_value_invariants(
        &bare,
        &packages,
        model_limits,
        request,
        route_ctx.bounds(),
        route_ctx.builder(),
        budget.storage(),
        &mut output_owner,
    );
    let identity = filament_contract_model::ContractSourceV1 {
        name: package.name().into(),
        lock: package.lock().clone(),
    };
    Ok((result, identity))
}

#[cfg(test)]
mod reader_failure_tests {
    use super::{equality_read_failure, package_refusal, RunCause};
    use filament_contract_model::{
        CatalogReadError, CheckedPackageIncomplete, CheckedPackageLimit, CheckedPackageRefusalCause,
    };
    use filament_exact::{CancelCause, LimitKind, Needed, PhysicalStop, Stop};
    use fsl_foundation::Code;
    use fsl_package::{
        PackageAdmissionReaderFailure as Failure, PackageAdmissionRefusal as Refusal,
    };
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-296-AC-9")]
    fn package_equality_intake_keeps_the_callers_first_stop() {
        use crate::command::analyze::deadline::{with_fake_now, DeadlineCheckpoint, RouteDeadline};
        use crate::command::{intake_with_bytes, FileCounts, RunError};
        use filament_exact::Cancel;
        use fsl_replay::{spine::RunRefusal, Operation};
        use std::sync::Arc;
        use std::time::Duration;

        let directory = tempfile::tempdir().unwrap();
        let equality = "equality.json";
        std::fs::write(directory.path().join(equality), b"{}").unwrap();
        let caller = Cancel::new();
        caller.cancel(CancelCause::Requested);
        let limit = Duration::from_millis(100);
        with_fake_now(
            Arc::new(move |checkpoint| match checkpoint {
                DeadlineCheckpoint::RunRequiredCallAdmission => limit,
                _ => Duration::ZERO,
            }),
            || {
                let deadline = RouteDeadline::start(&caller, limit);
                let admission = Cancel::new();
                let child = deadline.for_required_call_admission(&admission);
                let mut intake = intake_with_bytes(directory.path(), FileCounts::default(), 64)
                    .unwrap()
                    .with_cancel(&admission);
                child.poll_at(DeadlineCheckpoint::RunRequiredCallAdmission);
                assert_eq!(admission.cause(), Some(CancelCause::Deadline));

                let before_read = intake.file(equality, 64).unwrap_err();
                assert!(matches!(&before_read, RunCause::SpineRun(refusal)
                    if matches!(refusal.as_ref(), RunRefusal::Cancelled(CancelCause::Deadline))));
                let during_read = intake.bounded_file(equality, 64).unwrap_err();
                assert!(matches!(
                    &during_read,
                    RunCause::InputCancelled {
                        cause: CancelCause::Deadline,
                        ..
                    }
                ));
                let first = caller.cause().unwrap();
                assert_eq!(first, CancelCause::Requested);
                for stop in [before_read, during_read] {
                    let mut cause = equality_read_failure(equality, stop);
                    cause.retain_required_call_stop(first);
                    let error = RunError::unlocated(Operation::Execute, cause);
                    let refusal = error.value().unwrap();
                    assert_eq!(error.category().exit_code(), 22);
                    assert_eq!(refusal["code"], "cancelled", "{refusal}");
                    assert_eq!(refusal["cause"], "requested", "{refusal}");
                    assert!(error.requirements().is_none());
                }

                let io_error = super::super::input_io(
                    &directory.path().join(equality),
                    std::io::ErrorKind::PermissionDenied.into(),
                );
                assert!(matches!(equality_read_failure(equality, io_error),
                    RunCause::ClauseRequest { member, .. } if member == "package.equality"));
            },
        );
    }

    fn refusal(failure: Failure, code: Code, cause: Option<CheckedPackageRefusalCause>) -> Refusal {
        Refusal {
            limit: None,
            code,
            cause,
            pointer: None,
            identity: None,
            reader_failure: Some(Box::new(failure)),
        }
    }

    fn reader_failures() -> Vec<(&'static str, Refusal, Code, Option<&'static str>)> {
        vec![
            (
                "catalog unavailable",
                refusal(
                    Failure::CatalogUnavailable(CatalogReadError::new(
                        "operations[0].kind",
                        "injected catalog failure",
                    )),
                    Code::RuntimeInvariant,
                    None,
                ),
                Code::RuntimeInvariant,
                Some("operation-catalog-unavailable"),
            ),
            (
                "reader incomplete",
                refusal(
                    Failure::Incomplete(CheckedPackageIncomplete {
                        limit_kind: CheckedPackageLimit::Bytes,
                        limit: 1,
                        consumed: 1,
                        path: None,
                    }),
                    Code::ResourceExhausted,
                    None,
                ),
                Code::ResourceExhausted,
                None,
            ),
            (
                "value limit stopped",
                refusal(
                    Failure::Stopped(Stop::ValueLimit {
                        limit: LimitKind::IntegerBits,
                        bound: 0,
                        needed: Needed::Exact(1),
                    }),
                    Code::StageLimitExceeded,
                    None,
                ),
                Code::StageLimitExceeded,
                None,
            ),
            (
                "cancelled",
                refusal(
                    Failure::Stopped(Stop::Cancelled {
                        cause: CancelCause::Deadline,
                    }),
                    Code::Cancelled,
                    None,
                ),
                Code::Cancelled,
                Some("deadline"),
            ),
            (
                "host allocation failed",
                refusal(
                    Failure::Stopped(Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: 32,
                    })),
                    Code::RuntimeInvariant,
                    None,
                ),
                Code::RuntimeInvariant,
                None,
            ),
        ]
    }

    /// The native-run file route preserves each typed reader outcome in its
    /// request result, including the non-package catalog skew.
    #[trace("FR-110-AC-16")]
    #[test]
    fn file_route_keeps_each_typed_reader_failure_class() {
        for (kind, refusal, expected_code, expected_cause) in reader_failures() {
            match (kind, package_refusal(refusal)) {
                (
                    "value limit stopped",
                    RunCause::NativeStop(Stop::ValueLimit {
                        limit: LimitKind::IntegerBits,
                        bound: 0,
                        needed: Needed::Exact(1),
                    }),
                )
                | (
                    "cancelled",
                    RunCause::NativeStop(Stop::Cancelled {
                        cause: CancelCause::Deadline,
                    }),
                )
                | (
                    "host allocation failed",
                    RunCause::NativeStop(Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: 32,
                    })),
                ) => {}
                (
                    kind,
                    RunCause::AnalyzePackage {
                        code,
                        cause: actual_cause,
                        pointer,
                        message,
                    },
                ) => {
                    assert_eq!(code, expected_code, "{kind}");
                    assert_eq!(actual_cause.as_deref(), expected_cause, "{kind}");
                    assert_eq!(
                        pointer.is_some(),
                        expected_code != Code::RuntimeInvariant,
                        "{kind}"
                    );
                    assert!(!message.is_empty(), "{kind}");
                }
                (kind, cause) => panic!("{kind} returned the wrong typed outcome: {cause:?}"),
            }
        }
    }
}

/// What a function claim reads from its request.
struct ClaimParts {
    name: String,
    arguments: Vec<(String, Box<serde_json::value::RawValue>)>,
    snapshot: fsl_replay::spine::SuppliedObservation,
    observation_limits: fsl_semantics::model::observation::ObservationLimits,
    supplied: filament_semantic_value::supplied_stop::SuppliedLimits,
    /// The run's value limits (FR-312 `bounds`).
    value_limits: filament_exact::ValueLimits,
    population_admission: fsl_semantics::model::population::PopulationAdmissionLimits,
}

/// FR-1039, FR-867: a `function` clause selection over a selected package
/// runs as the package call of that function over the selected snapshot, and
/// reports as the source route reports a function claim.
#[implements("FR-1039-AC-15")]
fn prepare_claim(
    parts: ClaimParts,
    admitted: AdmittedCommandPackage,
    overrides: &super::RequestOverrides<'_>,
) -> Result<PreparedPackageRun> {
    let ClaimParts {
        name,
        arguments,
        snapshot,
        observation_limits,
        supplied,
        value_limits,
        population_admission,
    } = parts;
    let wire_arguments = fsl_replay::spine::canonical_function_arguments(&arguments)
        .map_err(|error| invalid(&error.at, error.reason))?;
    let selection = fsl_replay_spine::spine::ClauseRunSelection::CanonicalFunction {
        name: name.clone(),
        arguments: wire_arguments.clone(),
        snapshot: snapshot.clone(),
        supplied,
    };
    let mut call = fsl_replay::spine::Call::new(name, Vec::new(), value_limits, supplied);
    call.wire_arguments = wire_arguments;
    call.canonical_values = true;
    call.snapshot = Some(fsl_replay::spine::CallSnapshot {
        observation: snapshot,
        limits: observation_limits,
        admission_limits: population_admission,
        relationship_selection: None,
        relationship_extents: None,
        relationship_navigation: None,
    });
    Ok(PreparedPackageRun {
        deadline: None,
        package: admitted.package,
        package_bytes: admitted.package_bytes,
        dependencies: admitted.dependencies,
        identities: admitted.identities,
        equality: admitted.equality,
        budget: admitted.budget,
        definition_catalog: admitted.definition_catalog,
        packages: admitted.packages,
        model_limits: admitted.model_limits,
        read_limits: admitted.read_limits,
        emit_output_bytes: super::overrides::stated_emit(overrides)
            .unwrap_or_else(|| fsl_replay::spine::PackageEmissionLimits::default().output_bytes),
        work: Work::Claim(Box::new(ClaimWork { call, selection })),
        // A clause run settles no proof.
        certification: CertificationPolicy::AdmitAny,
        item_limits: super::overrides::item_limits(overrides),
        selection: admitted.selection,
        models: admitted.models,
        sources: admitted.sources,
    })
}

/// The bounds and native-join allowance for one selection of the run,
/// observing the run's own cancellation. Every selection of an items request
/// starts from the same `i2.native_join_storage` allowance as a standalone
/// run.
#[implements("FR-255-AC-66")]
fn run_join_budget(
    bounds: &filament_exact::Bounds,
    limits: &fsl_package_base::V2ReadLimits,
) -> fsl_eval::simulation::model::ReferenceExecution {
    fsl_eval::simulation::model::ReferenceExecution::new(bounds, &limits.native_join_owner())
}

#[cfg(test)]
mod run_join_budget_tests {
    use super::*;

    /// FR-1039-AC-16: the budget a later selection of an items request
    /// starts with holds the same limits as the one the package read used,
    /// and observes the run's cancellation.
    #[test]
    fn a_selection_budget_holds_the_read_limits_and_the_run_cancel() {
        let stage = fsl_replay::spine::SpineLimits::default();
        let cancel = filament_exact::Cancel::new();
        let (bounds, _) = stage.imports.read_resources(&cancel);
        let budget = run_join_budget(&bounds, &stage.imports);
        assert_eq!(budget.storage().bound(), stage.imports.storage);
        assert_eq!(budget.bounds().limits(), bounds.limits());
        assert!(budget.bounds().poll().is_ok());
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert_eq!(
            budget.bounds().poll(),
            Err(filament_exact::Stop::Cancelled {
                cause: filament_exact::CancelCause::Requested
            })
        );
    }
}
