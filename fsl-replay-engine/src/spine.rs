// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked protocol views used by producers.

pub mod protocol_premises;
pub mod protocol_structure;

use filament_contract_model::CheckedPackageEvidence;
use filament_exact::Cancel;
#[cfg(feature = "filament-extraction")]
use filament_exact::{Bounds, StorageBudget};
#[cfg(feature = "filament-extraction")]
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::{diagnostic::Staged, SourceIdentity};
use fsl_package::UseEmissionBudget;
use fsl_package_base::{self as pkg, TemporalClockSelection};
#[cfg(feature = "filament-extraction")]
use fsl_replay_spine::route::route_ctx_with_owner;
use fsl_replay_spine::spine::{
    self,
    call_requirements::{CallRequirements, RunWithRequirements},
    call_site::{CallSite, CallSiteRefusal, CallSiteSelection, CallSiteUnit},
    AdmittedModels, AdmittedUnitList, CheckSubject, CheckedUnit, CompileRefusal, EmittedUnit,
    FrontEndFailure, PackageEmissionLimits, ParsedUnitSource, ProfileCatalogInput,
    ProfileCheckFailure, RequestClocks, RunRefusal, RunRequest, UnitCheckOptions,
};
#[cfg(feature = "filament-extraction")]
use fsl_replay_spine::spine::{
    CheckLimits, FenceCheckCause, FenceCheckRequest, FenceReport, FilamentFenceCheckCause,
    NativeFenceReport, NativeFenceRequest,
};
use ix_trace_rs::implements;

/// Run [`spine::check`] with the package writer.
pub fn check<'a>(
    subject: impl Into<CheckSubject<'a>>,
    options: UnitCheckOptions<'_>,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    spine::check::<UseEmissionBudget>(subject, options)
}

/// Map the selected semantic occurrence with the same producer as emission.
#[implements("FR-367-AC-5")]
pub fn bind_scalar_operands(
    admitted: &filament_contract_model::CheckedPackageV2,
    models: &AdmittedModels,
    checked: &CheckedUnit,
    call: &spine::Call,
    occurrence: &spine::ScalarOccurrence,
    environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<spine::BindOutcome, Box<RunRefusal>> {
    spine::bind_scalar_operands::<UseEmissionBudget>(
        admitted,
        models,
        checked,
        call,
        occurrence,
        environment,
        exec,
    )
}

/// Compile the clause with its recorded function modes under the ordinary check policy.
#[implements("FR-098-AC-34")]
pub fn check_clause(
    subject: CheckSubject<'_>,
    options: UnitCheckOptions<'_>,
    function_modes: Option<
        &std::collections::BTreeMap<String, filament_semantic_value::checking::CheckMode>,
    >,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    use spine::lifecycle::{check_controlled, CheckControls};
    check_controlled::<UseEmissionBudget>(
        subject,
        options,
        CheckControls {
            function_modes,
            ..CheckControls::default()
        },
    )
}

/// Run [`spine::check_with_profile_catalog`] with the package writer.
pub fn check_with_profile_catalog<'a>(
    subject: impl Into<CheckSubject<'a>>,
    profile_catalog: ProfileCatalogInput<'_>,
    options: UnitCheckOptions<'_>,
) -> Result<Staged<CheckedUnit>, ProfileCheckFailure> {
    spine::check_with_profile_catalog::<UseEmissionBudget>(subject, profile_catalog, options)
}

/// Run [`spine::check_units`] with the package writer.
pub fn check_units(
    admitted: &AdmittedUnitList,
    options: UnitCheckOptions<'_>,
) -> Result<Staged<Vec<CheckedUnit>>, FrontEndFailure> {
    spine::check_units::<UseEmissionBudget>(admitted, options)
}

/// Run [`spine::package`] with the package writer.
pub fn package(
    checked: &CheckedUnit,
    limits: PackageEmissionLimits,
    cancel: &Cancel,
) -> Result<Staged<EmittedUnit>, FrontEndFailure> {
    spine::package::<UseEmissionBudget>(checked, limits, cancel)
}

/// Run [`spine::package_with_temporal_selections`] with the package writer.
pub fn package_with_temporal_selections(
    checked: &CheckedUnit,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: PackageEmissionLimits,
    cancel: &Cancel,
) -> Result<Staged<EmittedUnit>, FrontEndFailure> {
    spine::package_with_temporal_selections::<UseEmissionBudget>(
        checked, selections, limits, cancel,
    )
}

/// Run [`spine::request_check_selections`] with the package writer.
pub fn request_check_selections(
    clocks: &RequestClocks,
    parsed: &ParsedUnitSource,
) -> Vec<TemporalClockSelection> {
    spine::request_check_selections::<UseEmissionBudget>(clocks, parsed)
}

/// Run [`spine::request_package_selections`] with the package writer.
pub fn request_package_selections(
    clocks: &RequestClocks,
    checked: &CheckedUnit,
    parsed: &[&ParsedUnitSource],
) -> Result<Vec<TemporalClockSelection>, Box<CompileRefusal>> {
    spine::request_package_selections::<UseEmissionBudget>(clocks, checked, parsed)
}

/// Run [`spine::request_available_package_selections`] with the package writer.
pub fn request_available_package_selections(
    clocks: &RequestClocks,
    checked: &CheckedUnit,
    parsed: &[&ParsedUnitSource],
) -> Result<Vec<TemporalClockSelection>, Box<CompileRefusal>> {
    spine::request_available_package_selections::<UseEmissionBudget>(clocks, checked, parsed)
}

/// Run [`spine::request_model_selections`] with the package writer.
pub fn request_model_selections(
    package: &pkg::CheckedPackage,
) -> Result<Vec<TemporalClockSelection>, Box<CompileRefusal>> {
    spine::request_model_selections::<UseEmissionBudget>(package)
}

/// Run [`spine::admission_evidence`] with the package writer.
pub fn admission_evidence(
    models: &AdmittedModels,
    checked: &CheckedUnit,
    emitted: &EmittedUnit,
    imports: fsl_package_base::V2ReadLimits,
    emit: fsl_package_base::EmitLimits,
    cancel: &filament_exact::Cancel,
) -> Result<CheckedPackageEvidence, Box<RunRefusal>> {
    spine::admission_evidence::<UseEmissionBudget>(models, checked, emitted, imports, emit, cancel)
}

/// Run [`spine::run`] with the package writer.
#[implements("FR-100-AC-27")]
pub fn run(request: RunRequest<'_>) -> Result<spine::CallExecution, Box<RunRefusal>> {
    spine::run::<UseEmissionBudget>(request)
}

/// Run [`spine::run_with_stop_at_step`] with the package writer.
#[implements("FR-277-AC-17")]
pub fn run_with_stop_at_step(
    request: RunRequest<'_>,
    exec: &fsl_foundation::exec::Exec<'_>,
    stop_at: filament_eval::StopAtStep,
) -> Result<spine::CallExecution, Box<RunRefusal>> {
    spine::run_with_stop_at_step::<UseEmissionBudget>(request, exec, stop_at)
}

/// Run [`spine::call_requirements::run_with_requirements`] with the package writer.
#[implements("FR-100-AC-27")]
pub fn run_with_requirements<T>(
    request: RunRequest<'_>,
    exec: &fsl_foundation::exec::Exec<'_>,
    read: impl FnOnce(&CheckedUnit, &CallRequirements) -> T,
) -> Result<(RunWithRequirements, T), Box<RunRefusal>> {
    spine::call_requirements::run_with_requirements::<UseEmissionBudget, _>(request, exec, read)
}

/// Run [`spine::call_requirements::compile_with_requirements`] with the package
/// writer.
#[implements("FR-961-AC-5")]
pub fn compile_with_requirements<T>(
    request: RunRequest<'_>,
    exec: &fsl_foundation::exec::Exec<'_>,
    read: impl FnOnce(&CheckedUnit, &CallRequirements) -> T,
) -> Result<T, Box<RunRefusal>> {
    spine::call_requirements::compile_with_requirements::<UseEmissionBudget, _>(request, exec, read)
}

/// Run [`spine::call_site::call_site`] with the package writer.
pub fn call_site<S: CallSiteSelection>(
    parser: &fsl_cst::ParserContext,
    source: SourceIdentity,
    unit: CallSiteUnit<'_>,
    inputs: spine::call_site::CallSiteInputs<'_>,
    selection: &S,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<CallSite<S::Site>, Box<CallSiteRefusal>> {
    spine::call_site::call_site::<UseEmissionBudget, _>(
        parser, source, unit, inputs, selection, exec,
    )
}

/// Run [`spine::check_fences`] with the package writer.
#[cfg(feature = "filament-extraction")]
pub fn check_fences(
    request: &FenceCheckRequest<'_>,
    limits: CheckLimits,
    bounds: &Bounds,
    builder: &StorageBudget,
) -> Result<Staged<FenceReport>, StageFailure<FilamentFenceCheckCause>> {
    let ctx = route_ctx_with_owner(bounds, builder.clone(), bounds.cancel());
    spine::check_fences::<UseEmissionBudget>(request, limits, &ctx)
}

/// Run [`spine::check_native_fences`] with the package writer.
#[cfg(feature = "filament-extraction")]
pub fn check_native_fences(
    request: &NativeFenceRequest<'_>,
    limits: CheckLimits,
    bounds: &Bounds,
    builder: &StorageBudget,
) -> Result<Staged<NativeFenceReport>, StageFailure<FenceCheckCause>> {
    let ctx = route_ctx_with_owner(bounds, builder.clone(), bounds.cancel());
    spine::check_native_fences::<UseEmissionBudget>(request, limits, &ctx)
}

/// Read the replay context from the same fixed-writer operation as the call.
#[implements("FR-100-AC-27")]
pub fn run_reading<T>(
    request: RunRequest<'_>,
    read: impl FnOnce(&CheckedUnit, &EmittedUnit, &AdmittedModels) -> Result<T, Box<RunRefusal>>,
) -> Result<(spine::CallExecution, T), Box<RunRefusal>> {
    spine::call::run_reading::<UseEmissionBudget, _>(request, read)
}
