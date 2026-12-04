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

/// The FR-517 files a `{directory}` selection reads.
const PACKAGE_FILE: &str = "checked-package.json";

/// The contract version the package route runs (FR-1039).
const CONTRACT_VERSION: &str = "filament.checked-package/v2";

/// A prepared call over a selected checked package: the admitted package,
/// its handoff witness rows when the selection is a directory, and the call.
pub struct PreparedPackageRun {
    dependencies: Vec<fsl_package::DependencyArtifact>,
    package: filament_contract_model::CheckedPackageV2,
    package_bytes: Vec<u8>,
    identities: Option<fsl_package::ReadIdentityRows>,
    equality: Option<fsl_package::ReadEqualityRows>,
    budget: filament_contract_model::NativeJoinBudget,
    definition_catalog: fsl_semantics::library::bundle::DefinitionCatalog,
    packages: fsl_semantics::model::intake::PackageInput,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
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
    accounting: filament_exact::ScalarLimits,
    observation_limits: fsl_semantics::model::observation::ObservationLimits,
}

/// What a package run does once the package is admitted.
enum Work {
    /// FR-945: call a function the package names.
    Call(
        Box<fsl_replay::spine::Call>,
        Option<super::requirements::Requirements>,
    ),
    /// FR-1039: lower a temporal clause the package names (FR-931).
    Lowering(Box<LoweringWork>),
    /// FR-1039: run a temporal clause the package names over record samples.
    Clause(Box<ClauseWork>),
}

/// A `clause` run over a selected package: the clause, the trace it reads and
/// the selection the result echoes.
struct ClauseWork {
    name: String,
    trace: fsl_replay::spine::TraceInput,
    /// The object the clause's `over` parameter names, for a trace of
    /// snapshots; `None` for a trace of record samples.
    over: Option<fsl_replay::spine::OverObject>,
    /// The progress ledger the request carries.
    ledger: Option<fsl_replay::spine::ProgressLedger>,
    /// The snapshot documents the trace names.
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    observation_limits: fsl_semantics::model::observation::ObservationLimits,
    selection: fsl_replay::spine::ClauseRunSelection,
    accounting: filament_exact::ScalarLimits,
    progress_capacity: u64,
}

/// The package bytes and handoff rows admitted for a selected package. The
/// export route shares this reader so package execution and mapping apply the
/// same strict V2 admission and file/directory handoff rules.
pub(super) struct AdmittedPackage {
    pub(super) dependencies: Vec<fsl_package::DependencyArtifact>,
    pub(super) package: filament_contract_model::CheckedPackageV2,
    pub(super) package_bytes: Vec<u8>,
    pub(super) identities: Option<fsl_package::ReadIdentityRows>,
    pub(super) equality: Option<fsl_package::ReadEqualityRows>,
    pub(super) budget: filament_contract_model::NativeJoinBudget,
    pub(super) definition_catalog: fsl_semantics::library::bundle::DefinitionCatalog,
    pub(super) packages: fsl_semantics::model::intake::PackageInput,
    pub(super) model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    pub(super) relationship_navigation: Option<std::collections::BTreeSet<String>>,
    pub(super) snapshot: Option<Vec<u8>>,
    /// The observation files [`admit_files`] read, in the order it was given.
    pub(super) observations: Vec<Vec<u8>>,
    pub(super) selection: serde_json::Value,
    pub(super) models: Vec<fsl_foundation::Source>,
    pub(super) sources: Vec<fsl_foundation::Source>,
}

impl PreparedPackageRun {
    pub(super) fn bind_population_argument(
        &mut self,
        parameter: &str,
        object: fsl_semantics::model::observation::SelectedObject,
    ) -> Result<()> {
        let Work::Call(call, _) = &mut self.work else {
            return Err(invalid(
                "call",
                "a population argument belongs to a call selection",
            ));
        };
        let argument = call
            .wire_arguments
            .iter_mut()
            .find(|argument| argument.parameter == parameter)
            .ok_or_else(|| invalid("parameter", "the expanded argument names its parameter"))?;
        argument.selected_object = Some(object);
        Ok(())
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

/// The request-stage refusal of a package the strict reader refused, with
/// the reader's pointer under `/request/package` (FR-1039).
#[implements("FR-1039-AC-7", "FR-110-AC-16", "FR-255-AC-51", "FR-286-AC-42")]
#[ix_trace_rs::string_edge]
fn package_refusal(refusal: fsl_package::PackageAdmissionRefusal) -> RunCause {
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
#[implements("FR-1039-AC-1", "FR-1052-AC-17")]
pub(super) fn prepare(
    directory: &Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    dependent_bytes: usize,
    overrides: &super::RequestOverrides<'_>,
) -> Result<PreparedPackageRun> {
    validate_request(request)?;
    let stage = overrides.spine_limits();
    if package.source_package.is_some() {
        return Err(invalid(
            "package.source_package",
            "source_package is only selected with package export",
        ));
    }
    if request.clause.is_some() && package.file.is_some() {
        return Err(RunCause::RequiresDirectory {
            member: "clause".to_owned(),
        });
    }
    for (present, member) in [
        (request.items.is_some(), "items"),
        (request.verification_plan.is_some(), "verification_plan"),
        (request.model_based_test.is_some(), "model_based_test"),
    ] {
        if present {
            return Err(invalid(
                member,
                "running this member over a selected checked package is not implemented yet",
            ));
        }
    }
    if let Some(clause) = &request.clause {
        return prepare_clause(
            directory,
            request,
            package,
            clause,
            dependent_bytes,
            overrides,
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
    let mut spine_call = super::read_call(call, request)?;
    let admitted = admit(
        directory,
        request,
        package,
        dependent_bytes,
        call.snapshot.as_deref(),
        &stage,
    )?;
    if let Some(bytes) = &admitted.snapshot {
        let limits = overrides.observation_limits().unwrap_or_default();
        let (snapshot_bytes, relationship_extents) =
            super::relationships::snapshot_document(bytes, call.relationships.as_ref())?;
        let observation =
            fsl_replay::spine::SuppliedObservation::from_document("snapshot", snapshot_bytes)
                .map_err(|error| invalid(&error.member, error.reason))?;
        spine_call.snapshot = Some(fsl_replay::spine::CallSnapshot {
            observation,
            limits,
            admission_limits: overrides.population_admission_limits(),
            relationship_selection: call.relationships.clone(),
            relationship_extents,
            relationship_navigation: admitted.relationship_navigation.clone(),
        });
    }
    let certification = super::analyze::certification_from_profile_selections(
        super::analyze::read_certification_override(request.require_certified.clone())?,
        &admitted.package.lock().profile_selections,
    );
    Ok(PreparedPackageRun {
        package: admitted.package,
        package_bytes: admitted.package_bytes,
        dependencies: admitted.dependencies,
        identities: admitted.identities,
        equality: admitted.equality,
        budget: admitted.budget,
        definition_catalog: admitted.definition_catalog,
        packages: admitted.packages,
        model_limits: admitted.model_limits,
        work: Work::Call(Box::new(spine_call), requirements),
        certification,
        item_limits: super::overrides::item_limits(overrides),
        selection: admitted.selection,
        models: admitted.models,
        sources: admitted.sources,
    })
}

/// FR-1039: prepare a `clause` request over a selected package. The package
/// form reads a `temporal` selection of a clause: over a finite trace or a
/// lasso of record samples, or over snapshots of its model world (a finite
/// trace, a lasso or a model-arm behaviour). Any other selection refuses here,
/// before a file is opened. A run builds states over the package's model
/// world, so a `{file}` selection refuses it.
#[ix_trace_rs::string_edge]
fn prepare_clause(
    directory: &Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    clause: &wire::ClauseRun,
    dependent_bytes: usize,
    overrides: &super::RequestOverrides<'_>,
) -> Result<PreparedPackageRun> {
    use fsl_replay::spine::{
        read_clause_selection, ClauseRunSelection, ClauseSelectionPartsKind, SuppliedObservation,
        TraceInput,
    };

    if request.call.is_some() || request.tl_lowering.is_some() {
        return Err(invalid(
            "clause",
            "tl_lowering, call and clause are mutually exclusive",
        ));
    }
    if package.file.is_some() {
        return Err(RunCause::RequiresDirectory {
            member: "clause".to_owned(),
        });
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
        .map_err(|error| invalid(&error.member, error.reason))?;
    if !matches!(parts, ClauseSelectionPartsKind::Temporal { .. }) {
        return Err(not_read("clause.selection"));
    }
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
                .map_err(|error| invalid(&error.member, error.reason))?
        }
    };
    let stage = overrides.spine_limits();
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
    let admitted = admit_files(directory, request, package, dependent_bytes, &files, &stage)?;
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
            .map_err(|error| invalid(&error.member, error.reason))?;
        observation.path = Some(file.clone());
        observations.insert(key.clone(), observation);
    }
    let ledger = match clause.selection.ledger_path() {
        Some(_) => admitted
            .observations
            .get(observed)
            .map(|bytes| {
                fsl_replay::spine::read_ledger(bytes)
                    .map_err(|error| invalid(&error.member, error.reason))
            })
            .transpose()?,
        None => None,
    };
    let selection = read_clause_selection(parts, &observations, ledger)
        .map_err(|error| invalid(&error.member, error.reason))?;
    let (name, trace, over, ledger) = match &selection {
        ClauseRunSelection::SampledTemporal {
            name,
            trace,
            ledger,
        } => {
            let runs = match trace {
                TraceInput::Finite(positions) => !positions.is_empty(),
                TraceInput::Lasso { repeat, .. } => !repeat.is_empty(),
                TraceInput::Model { .. } => false,
                TraceInput::Progressed { .. }
                | TraceInput::Timestamped { .. }
                | TraceInput::Timed { .. } => true,
            };
            if !runs {
                return Err(not_read("clause.selection.trace"));
            }
            (name, trace, None, ledger.clone())
        }
        ClauseRunSelection::Temporal {
            name,
            trace,
            over,
            ledger,
        } => (name, trace, Some(over.clone()), ledger.clone()),
        ClauseRunSelection::Clause(_)
        | ClauseRunSelection::ClauseWithPath { .. }
        | ClauseRunSelection::Function { .. }
        | ClauseRunSelection::CanonicalFunction { .. }
        | ClauseRunSelection::Frame { .. } => return Err(not_read("clause.selection")),
    };
    // FR-106: the snapshot documents the trace names, as `read_clause_run_request`
    // collects them.
    let mut snapshots = std::collections::BTreeMap::new();
    for observation in observations.into_values() {
        match observation.format.as_str() {
            "filament.state.snapshot/v1" => {
                snapshots.insert(observation.reference, observation.bytes);
            }
            "filament.state.invocation/v1" => {}
            _ => return Err(invalid("observation", "unsupported document format")),
        }
    }
    let work = ClauseWork {
        name: name.clone(),
        trace: trace.clone(),
        over,
        ledger,
        snapshots,
        observation_limits,
        selection: selection.clone(),
        accounting: overrides.accounting_over(super::call_accounting(&clause.accounting)),
        progress_capacity: stage.progress.covered_positions,
    };
    Ok(PreparedPackageRun {
        package: admitted.package,
        package_bytes: admitted.package_bytes,
        dependencies: admitted.dependencies,
        identities: admitted.identities,
        equality: admitted.equality,
        budget: admitted.budget,
        definition_catalog: admitted.definition_catalog,
        packages: admitted.packages,
        model_limits: admitted.model_limits,
        work: Work::Clause(Box::new(work)),
        // A clause or lowering run settles no proof.
        certification: CertificationPolicy::AdmitAny,
        item_limits: super::overrides::item_limits(overrides),
        selection: admitted.selection,
        models: admitted.models,
        sources: admitted.sources,
    })
}

/// Run the clause of a prepared `clause` request over the package's own
/// nodes and evaluator.
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-67")]
fn execute_clause(
    bare: &fsl_package::BarePackage<'_>,
    packages: &fsl_semantics::model::intake::PackageInput,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    sources: &[fsl_foundation::Source],
    native_join_budget: std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
    work: ClauseWork,
) -> Result<RunResult> {
    let not_read = |reason: String| invalid("clause.selection", reason);
    let model = if matches!(work.trace, fsl_replay::spine::TraceInput::Timed { .. }) {
        fsl_eval::simulation::model::PackageModelInput::of_timed_trace(bare, packages, model_limits)
    } else {
        fsl_eval::simulation::model::PackageModelInput::of(bare, packages, model_limits)
    }
    .map_err(|refusal| not_read(refusal.to_string()))?;
    let model = model.with_reference_budget(
        std::sync::Arc::clone(&native_join_budget),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let package = bare.package();
    let found = package_binding(package, &work.name)?
        .claim
        .as_ref()
        .map(|claim| {
            let (source_clause, _evaluator_clause) = model
                .temporal_run_clause_with_source(
                    claim,
                    filament_semantic_value::checking::CheckingLimits::default().nodes(),
                )
                .map_err(clause_form_not_read)?;
            Ok::<_, RunCause>((source_clause, claim.node().clone()))
        })
        .transpose()?;
    let report = match &work.over {
        None => *fsl_replay::spine::run_package_sampled_authenticated_with_budget(
            &fsl_replay::spine::PackageSampledRequest {
                package: bare,
                sources,
                ledger: work.ledger.as_ref(),
                evaluator: bare.into(),
                progress_capacity: work.progress_capacity,
                name: &work.name,
                clause: found.as_ref().map(|(clause, key)| (clause, key)),
                types: model.input().types,
                trace: &work.trace,
                accounting: work.accounting,
            },
            bare.package(),
            native_join_budget,
        )
        .map_err(selection_not_read)?,
        Some(over) => {
            let input = fsl_replay::PackageModelCheckInput::from(model.input());
            fsl_replay::spine::run_package_snapshots(&fsl_replay::spine::PackageSnapshotRequest {
                sources,
                progress_capacity: work.progress_capacity,
                package: bare,
                input: &input,
                name: &work.name,
                clause: found.as_ref().map(|(clause, key)| (clause, key)),
                packages,
                model_limits,
                snapshots: &work.snapshots,
                observation_limits: work.observation_limits,
                accounting: work.accounting,
                trace: &work.trace,
                over,
                ledger: work.ledger.as_ref(),
                emit: fsl_replay::spine::PackageLimits::default().emit(),
            })
            .map_err(selection_not_read)?
        }
    };
    output::clause_report(report, &work.selection)
}

/// FR-1039, FR-267 "Run identity wire": the binding of a clause run of `name`
/// over the admitted `package`, as the source route writes it.
#[implements("FR-267-AC-42")]
fn package_binding(
    package: &filament_contract_model::CheckedPackageV2,
    name: &str,
) -> Result<fsl_replay::spine::RunBinding> {
    fsl_replay::spine::RunBinding::of_admitted(package, name)
        .ok_or_else(|| RunCause::TlFault("an admitted clause node has a key".to_owned()))
}

#[implements("FR-531-AC-69")]
fn clause_form_not_read(refusal: fsl_eval::simulation::model::PendingClauseForm) -> RunCause {
    use fsl_eval::simulation::model::PendingClauseForm;
    let error = match refusal {
        PendingClauseForm::Use(refusal) => {
            fsl_replay::ReferenceOutputError::UseForm(Box::new(refusal))
        }
        PendingClauseForm::BudgetUnavailable => fsl_replay::ReferenceOutputError::BudgetUnavailable,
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

#[implements("FR-531-AC-69")]
fn selection_not_read(refusal: fsl_replay::spine::PackageSelectionNotRead) -> RunCause {
    use fsl_replay::spine::PackageSelectionNotRead;
    match refusal {
        PackageSelectionNotRead::Selection { member, reason } => invalid(member, reason),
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
    )?;
    Ok(PreparedPackageRun {
        package: admitted.package,
        package_bytes: admitted.package_bytes,
        dependencies: admitted.dependencies,
        identities: admitted.identities,
        equality: admitted.equality,
        budget: admitted.budget,
        definition_catalog: admitted.definition_catalog,
        packages: admitted.packages,
        model_limits: admitted.model_limits,
        work: Work::Lowering(Box::new(LoweringWork {
            lowering,
            snapshot: admitted.snapshot,
            accounting: overrides.accounting_over(fsl_replay::AccountingLimits::default().0),
            observation_limits: overrides.observation_limits().unwrap_or_default(),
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
) -> Result<AdmittedPackage> {
    let mut admitted = admit_files(
        directory,
        request,
        package,
        dependent_bytes,
        snapshot.as_slice(),
        stage,
    )?;
    admitted.snapshot = admitted.observations.pop();
    Ok(admitted)
}

/// [`admit`] reading the observation files `files` beside the package, as the
/// source route reads the observations of a `clause` request: each file once,
/// counted against the same selected-file and byte ceilings.
#[implements("FR-255-AC-51")]
pub(super) fn admit_files(
    directory: &Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    dependent_bytes: usize,
    files: &[&str],
    stage: &fsl_replay::spine::SpineLimits,
) -> Result<AdmittedPackage> {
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
            observations: files.len() + request.sources.as_ref().map_or(0, Vec::len),
            extensions: request.extensions.len(),
        },
        dependent_bytes,
    )?;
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
    let supplied = super::package_input_from_selected_models(
        intake.parser_context(),
        &request.models,
        &documents,
    )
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
            let evidence = fsl_package::checked_package_evidence(
                &supplied,
                &std::collections::BTreeMap::new(),
            )
            .map_err(package_refusal)?;
            let mut budget = limits.native_join_budget();
            let admitted = fsl_package::admit_checked_package_with_catalog(
                &bytes,
                &evidence,
                &definition_catalog,
                limits,
                &mut budget,
            )
            .map_err(package_refusal)?;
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
            let equality =
                read_equality_file(directory, &mut intake, equality_file.as_deref(), &admitted)?;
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
    let relationship_navigation = if let Some(selection) = request
        .call
        .as_ref()
        .and_then(|call| call.relationships.as_ref())
    {
        Some(super::relationships::validate_package_mappings(
            selection,
            admitted.selected_model_packages().map(ToOwned::to_owned),
            &supplied,
        )?)
    } else {
        None
    };
    let observations = files
        .iter()
        .map(|file| intake.file(file, intake.remaining))
        .collect::<Result<Vec<_>>>()?;
    Ok(AdmittedPackage {
        dependencies,
        package: admitted,
        package_bytes,
        identities,
        equality,
        budget,
        definition_catalog,
        packages: supplied,
        model_limits: stage.model,
        relationship_navigation,
        snapshot: None,
        observations,
        selection,
        models: documents
            .iter()
            .map(|document| document.source().clone())
            .collect(),
        sources,
    })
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
        .map_err(|cause| match cause {
            limit @ RunCause::Limit(_) => limit,
            _ => invalid(
                "package.equality",
                format!("the equality file at {path} cannot be read"),
            ),
        })?;
    fsl_package::ReadEqualityRows::read(&bytes, package)
        .map(Some)
        .map_err(|refusal| {
            let variant = match &refusal {
                fsl_package::EqualityFileRefusal::Malformed { .. } => "Malformed",
                fsl_package::EqualityFileRefusal::Format(_) => "Format",
                fsl_package::EqualityFileRefusal::Unjoined { .. } => "Unjoined",
            };
            RunCause::AnalyzePackage {
                code: fsl_foundation::Code::InvalidPackage,
                cause: Some("refused-file".to_owned()),
                pointer: Some("/request/package/equality".to_owned()),
                message: format!(
                    "invalid_package/refused-file at /request/package/equality: {path}: \
                     {variant}: {refusal}"
                ),
            }
        })
}

/// The identity rows a package run joins: a handoff's own, or, for a `{file}`
/// selection with none, the selected-model admission of the package's declared
/// models, so bare projection sees the same authenticated declaration
/// identities as the source route. The admission's original typed refusal
/// propagates before any projection row is built.
fn selected_identities(
    package: &filament_contract_model::CheckedPackageV2,
    packages: &fsl_semantics::model::intake::PackageInput,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    identities: Option<fsl_package::ReadIdentityRows>,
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
    let selected = fsl_semantics::model::intake::admit_unit(&selections, packages, model_limits)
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
pub(super) fn execute(prepared: PreparedPackageRun) -> Result<RunResult> {
    execute_inner(prepared, None)
}

pub(super) fn execute_with_settle(
    prepared: PreparedPackageRun,
    settle: &super::settle::Settle<'_>,
) -> Result<RunResult> {
    execute_inner(prepared, Some(settle))
}

#[ix_trace_rs::string_edge]
#[implements("FR-945-AC-1")]
fn execute_inner(
    prepared: PreparedPackageRun,
    settle: Option<&super::settle::Settle<'_>>,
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
        work,
        certification,
        item_limits,
        selection,
        models,
        sources,
    } = prepared;
    let identities = selected_identities(&package, &packages, model_limits, identities)?;
    let bare = fsl_package::BarePackage::new(&package)
        .with_dependency_artifacts(&dependencies, &mut budget)
        .and_then(|package| {
            package
                .with_supply(
                    fsl_package::BareSupply {
                        identities: &identities,
                        equality: equality.as_ref(),
                    },
                    &mut budget,
                )
                .map_err(fsl_package::DependencyJoinRefusal::from)
        })
        .map_err(super::analyze::dependency_join_cause)?;
    let (call, requirements) = match work {
        Work::Call(call, requirements) => (*call, requirements),
        Work::Clause(work) => {
            let mut result = execute_clause(
                &bare,
                &packages,
                model_limits,
                &sources,
                std::sync::Arc::new(std::sync::Mutex::new(budget)),
                *work,
            )?;
            result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
            return Ok(result);
        }
        Work::Lowering(work) => {
            let LoweringWork {
                lowering,
                snapshot,
                accounting,
                observation_limits,
            } = *work;
            let lowered = super::tl::lower_over_package(
                &bare,
                &lowering,
                &super::tl::PackageRun {
                    sources: &sources,
                    packages: &packages,
                    model_limits,
                    snapshot: snapshot.as_deref(),
                    accounting,
                    observation_limits,
                },
            )?;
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
                    reported.report.binding = Some(Box::new(package_binding(
                        bare.package(),
                        &reported.selection.clause_name(),
                    )?));
                    output::clause_report(*reported.report, &reported.selection)?
                }
            };
            result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
            return Ok(result);
        }
    };
    let (objects, snapshot_views) = if let Some(snapshot) = &call.snapshot {
        let provision = std::collections::BTreeMap::from([(
            snapshot.observation.reference.clone(),
            snapshot.observation.bytes.clone(),
        )]);
        bare.admit_call_snapshot_with_provenance(
            &packages,
            model_limits,
            &provision,
            &snapshot.observation.reference,
            snapshot.limits,
        )
        .map(|(objects, _, views)| (objects, Some(views)))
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
                    RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::ObjectEnvironment(
                        record,
                    )))
                }
                AdmissionFailure::Incomplete(record) => RunCause::SpineRun(Box::new(
                    fsl_replay::spine::RunRefusal::ObjectEnvironment(record),
                )),
                AdmissionFailure::Fault(fault) => {
                    RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(fault)))
                }
            }
        })?
    } else {
        (
            fsl_semantics::model::object_environment::ObjectEnvironment::default(),
            None,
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
                    .map_err(|error| invalid(&error.path, error.reason))?;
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
            let digest =
                quire_canonical::sha256(&package_document, quire_canonical::Limits::new(u64::MAX))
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
                let mut result =
                    output::spine_run_result_for_package(&selection, &call.function, outcome)?;
                result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
                return Ok(result);
            }
        }
    }
    let cancel = filament_exact::Cancel::new();
    let called = match &snapshot_views {
        Some(views) => fsl_replay::spine::run_package_with_snapshot_views(
            &bare,
            &call,
            &objects,
            views,
            &mut budget,
            &sources,
            &cancel,
        ),
        None => fsl_replay::spine::run_package_with_sources_and_budget(
            &bare,
            &call,
            &objects,
            fsl_replay::spine::DomainPackages {
                packages: &packages,
                limits: model_limits,
            },
            &mut budget,
            &sources,
            &cancel,
        ),
    };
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
        Some(settle_value_call(ValueCall {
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
            definition_catalog: &definition_catalog,
        })?)
    } else {
        None
    };
    let mut result = output::spine_run_result_for_package_with_items(
        &selection,
        &call.function,
        outcome,
        settled,
    )?;
    result.sources = crate::Sources::from_sources(models.into_iter().chain(sources));
    Ok(result)
}

struct ValueCall<'a> {
    bare: &'a fsl_package::BarePackage<'a>,
    bytes: &'a [u8],
    dependencies: &'a [fsl_package::DependencyArtifact],
    identities: &'a fsl_package::ReadIdentityRows,
    packages: &'a fsl_semantics::model::intake::PackageInput,
    function: &'a str,
    requirements: &'a super::requirements::Requirements,
    settle: &'a super::settle::Settle<'a>,
    certification: CertificationPolicy,
    limits: fsl_analyze::analyze::AnalyzeLimits,
    budget: filament_contract_model::NativeJoinBudget,
    definition_catalog: &'a fsl_semantics::library::bundle::DefinitionCatalog,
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
        definition_catalog,
    }: ValueCall<'_>,
) -> Result<fsl_analyze::analyze::document::SettledRun> {
    use fsl_analyze::analyze::document::{CallItem, ItemSelection, PackageRun, SubjectSelection};
    use fsl_package::AnalysisView;
    let graph = fsl_analyze::analyze::DocumentGraphs::of_bytes(bytes)
        .map_err(|_| RunCause::AnalyzeFault)?;
    let resolved = super::settle::resolve_held_claims_in(&graph, requirements)?;
    let original = requirements;
    let requirements = resolved.as_ref();
    let declarations = bare.declared_names();
    let owners = declarations
        .iter()
        .filter(|(name, _)| name == function)
        .collect::<Vec<_>>();
    let [(_, owner)] = owners.as_slice() else {
        return Err(RunCause::AnalyzeFault);
    };
    let mut items = Vec::new();
    let mut selections = Vec::new();
    let mut claims = Vec::new();
    for &position in bare.value_validity_records_of(owner) {
        let row = bare
            .requirement_items()
            .get(position)
            .ok_or(RunCause::AnalyzeFault)?;
        if row.kind != filament_contract_model::CapabilityKind::ValueValidity {
            return Err(invalid(
                "call.requirements",
                format!("unsupported requirement kind: {:?}", row.kind),
            ));
        }
        let claim = filament_semantic_value::provenance::OccurrenceKey::new(
            bare.node_key(&row.claim).ok_or_else(|| RunCause::AnalyzePackage {
                code: fsl_foundation::Code::UnsupportedConstruct,
                cause: Some("not-yet-implemented".to_owned()),
                pointer: Some("/call/requirements".to_owned()),
                message: "value-validity-record-unresolved-holder: typed requirement references have no document-held identity".to_owned(),
            })?,
            filament_exact::Origin::new(
                filament_exact::Role::new("expression"),
                row.occurrence.ordinal,
            ),
        );
        let wire = fsl_replay::claim_locus_wire(&claim).map_err(|_| RunCause::AnalyzeFault)?;
        let named = requirements.named_for(&wire);
        items.push(CallItem {
            claim,
            request_index: fsl_foundation::RequestIndex::new(position),
            backend: named.backend.clone(),
            options: named.options.clone(),
        });
        selections.push(ItemSelection {
            claim: Some(function.to_owned()),
            kind: Some("value-validity".to_owned()),
            backend: named
                .backend
                .as_ref()
                .map(|backend| backend.as_str().to_owned()),
            options: Some(named.options.clone()),
            ..ItemSelection::default()
        });
        claims.push(wire);
    }
    if let Some(position) = requirements
        .items
        .iter()
        .position(|entry| !claims.contains(&entry.claim))
    {
        return Err(RunCause::UnknownRequirementClaim {
            claim: original.items[position].claim.clone(),
        });
    }
    let documents = fsl_semantics::model::observation::DocumentProvision::new();
    let subject = SubjectSelection::default_over(&documents);
    let identity_bytes = identities
        .to_bytes(bare.package())
        .map_err(|_| RunCause::AnalyzeFault)?;
    fsl_analyze::analyze::document::settle_package_call(
        PackageRun {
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
            budget,
            certification,
            invocation: None,
        },
        function,
        &items,
        settle.negotiate,
        settle.cancel,
    )
    .map_err(|error| match error {
        fsl_analyze::analyze::document::PackageRunError::Document(
            fsl_analyze::analyze::document::AnalyzeDocumentError::Refused(refusal),
        ) => RunCause::AnalyzeRefused(Box::new(refusal)),
        other @ fsl_analyze::analyze::document::PackageRunError::Pending(_) => {
            RunCause::AnalyzePackage {
                code: fsl_foundation::Code::UnsupportedConstruct,
                cause: Some("not-yet-implemented".to_owned()),
                pointer: Some("/call/requirements".to_owned()),
                message: other.to_string(),
            }
        }
        other => invalid("call.requirements", other.to_string()),
    })
}

/// One `value_invariants` item prepared over a selected package (FR-652,
/// FR-940): the admitted package with its supply, and the item's own request.
pub(super) struct PreparedValueInvariants {
    package: filament_contract_model::CheckedPackageV2,
    dependencies: Vec<fsl_package::DependencyArtifact>,
    identities: Option<fsl_package::ReadIdentityRows>,
    equality: Option<fsl_package::ReadEqualityRows>,
    budget: filament_contract_model::NativeJoinBudget,
    packages: fsl_semantics::model::intake::PackageInput,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    request: fsl_replay::spine::ValueInvariantsBatchRequest,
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
#[implements("FR-940-AC-65", "FR-940-AC-68")]
pub(super) fn prepare_value_invariants(
    directory: &Path,
    request: &wire::Request,
    package: &wire::RunPackageSelection,
    dependent_bytes: usize,
    overrides: &super::RequestOverrides<'_>,
    input: &super::items::ValueInvariantInput<'_>,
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
        serde_json::from_value(input.observations.clone()).map_err(RunCause::Json)?;
    let accounting: wire::Accounting = serde_json::from_value(
        input
            .accounting
            .cloned()
            .unwrap_or_else(|| serde_json::json!({})),
    )
    .map_err(RunCause::Json)?;
    let requested: Option<fsl_replay::spine::ObservationLimitsWire> = input
        .observation_limits
        .cloned()
        .map(serde_json::from_value)
        .transpose()
        .map_err(RunCause::Json)?;
    let observation_limits = match overrides.observation_limits() {
        Some(_) if requested.is_some() => {
            return Err(invalid(
                "observation_limits",
                "request member and an observation limit override were both supplied",
            ));
        }
        Some(limits) => limits,
        None => fsl_replay::spine::ObservationLimitsWire::resolve(requested.as_ref())
            .map_err(|error| invalid(&error.member, error.reason))?,
    };
    let mut files: Vec<&str> = Vec::new();
    for file in observation_files.values() {
        if !files.contains(&file.as_str()) {
            files.push(file);
        }
    }
    let admitted = admit_files(directory, request, package, dependent_bytes, &files, &stage)?;
    let mut observations = std::collections::BTreeMap::new();
    for (key, file) in &observation_files {
        let bytes = files
            .iter()
            .position(|candidate| *candidate == file.as_str())
            .and_then(|index| admitted.observations.get(index))
            .ok_or_else(|| invalid("items.observations", "an observation file was not read"))?;
        let mut observation =
            fsl_replay::spine::SuppliedObservation::from_document(key, bytes.clone())
                .map_err(|error| invalid(&error.member, error.reason))?;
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
            accounting: overrides.accounting_over(super::call_accounting(&accounting)),
        },
    })
}

/// FR-652, FR-940: run a prepared `value_invariants` item over the package's
/// own admitted facts. The admission and accounting are the source route's own
/// ([`fsl_replay::spine::run_value_invariants`]); only the invariant bodies'
/// evaluator is the package's, and the funded read of its invariant table
/// continues the one native ledger the package's admission started.
///
/// The outer error stops the request; the inner one is this item's refusal.
///
/// # Errors
///
/// A package whose model input or identity supply did not read.
#[implements("FR-940-AC-65", "FR-940-AC-68")]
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
    } = prepared;
    let identities = selected_identities(&package, &packages, model_limits, identities)?;
    let bare = fsl_package::BarePackage::new(&package)
        .with_dependency_artifacts(&dependencies, &mut budget)
        .and_then(|package| {
            package
                .with_supply(
                    fsl_package::BareSupply {
                        identities: &identities,
                        equality: equality.as_ref(),
                    },
                    &mut budget,
                )
                .map_err(fsl_package::DependencyJoinRefusal::from)
        })
        .map_err(super::analyze::dependency_join_cause)?;
    let model = fsl_eval::simulation::model::PackageModelInput::of(&bare, &packages, model_limits)
        .map_err(|refusal| invalid("value_invariants", refusal.to_string()))?;
    let input = model.input();
    let cancel = filament_exact::Cancel::new();
    let result = fsl_replay::spine::run_value_invariants(
        input.model_inputs(),
        input.types,
        input.operations,
        &packages,
        model_limits,
        request,
        |observations, meter| {
            fsl_eval::value::evaluate_bare_value_invariant_selection(
                &bare,
                observations,
                meter,
                &mut budget,
                &cancel,
            )
            .map_err(|failure| match failure {
                fsl_eval::value::BareValueInvariantFailure::Funding(failure) => {
                    fsl_replay::spine::ValueInvariantsBatchFailure::Funding(failure)
                }
                fsl_eval::value::BareValueInvariantFailure::Call(failure) => {
                    fsl_replay::spine::ValueInvariantsBatchFailure::Evaluation(failure)
                }
            })
        },
    );
    let identity = filament_contract_model::ContractSourceV1 {
        name: package.name().into(),
        lock: package.lock().clone(),
    };
    Ok((result, identity))
}

#[cfg(test)]
mod reader_failure_tests {
    use super::{package_refusal, RunCause};
    use filament_contract_model::{
        CatalogReadError, CheckedPackageBudgetIncomplete, CheckedPackageHostAllocationFailed,
        CheckedPackageIncomplete, CheckedPackageLimit, CheckedPackageReadExhausted,
        CheckedPackageRefusalCause, NativeJoinLocus, NativeJoinLocusSource,
        PackageReadDeniedCharge, PackageReadResource, PackageReadStage,
    };
    use fsl_foundation::Code;
    use fsl_package::{
        PackageAdmissionReaderFailure as Failure, PackageAdmissionRefusal as Refusal,
    };
    use ix_trace_rs::trace;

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
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::PackageRead(PackageReadStage::Envelope, 0),
            form: "package_bytes",
        };
        let denied = PackageReadDeniedCharge {
            resource: PackageReadResource::Work,
            amount: 1,
        };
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
                "budget incomplete",
                refusal(
                    Failure::BudgetIncomplete(CheckedPackageBudgetIncomplete {
                        denied: PackageReadDeniedCharge {
                            resource: PackageReadResource::Work,
                            amount: 1,
                        },
                        limit: 0,
                        consumed: 0,
                        path: None,
                    }),
                    Code::StageLimitExceeded,
                    Some(CheckedPackageRefusalCause::InsufficientNextCharge),
                ),
                Code::StageLimitExceeded,
                Some("insufficient-next-charge"),
            ),
            (
                "diagnostic budget exhausted",
                refusal(
                    Failure::Exhausted(CheckedPackageReadExhausted {
                        denied,
                        configured_bound: 0,
                        locus,
                        pending: None,
                    }),
                    Code::StageLimitExceeded,
                    Some(CheckedPackageRefusalCause::InsufficientNextCharge),
                ),
                Code::StageLimitExceeded,
                Some("insufficient-next-charge"),
            ),
            (
                "host allocation failed",
                refusal(
                    Failure::HostAllocationFailed(CheckedPackageHostAllocationFailed {
                        stage: PackageReadStage::Envelope,
                        locus,
                        requested: 32,
                        consumed: 64,
                    }),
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
            let cause = package_refusal(refusal);
            let RunCause::AnalyzePackage {
                code,
                cause: actual_cause,
                pointer,
                message,
            } = cause
            else {
                panic!("{kind} must remain a typed package outcome");
            };
            assert_eq!(code, expected_code, "{kind}");
            assert_eq!(actual_cause.as_deref(), expected_cause, "{kind}");
            assert_eq!(
                pointer.is_some(),
                expected_code != Code::RuntimeInvariant,
                "{kind}"
            );
            assert!(!message.is_empty(), "{kind}");
        }
    }
}
