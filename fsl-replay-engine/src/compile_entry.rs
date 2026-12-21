// SPDX-License-Identifier: AGPL-3.0-or-later
//! The compile entries: [`compile_package`], [`compile_admitted`] and the
//! checked-closure acquisition, each over the one spine recompile replay runs.

use fsl_replay_certificate_check::execute::compilation::recompile_request;
use fsl_replay_spine::spine::lifecycle::EmittedUnitExt as _;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

use crate::application::{retain_compiled_closure, CheckedClosureCompilation};
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::limits::spine_limits::StageLimits;
use fsl_replay_spine::admitted::{context_of, AdmittedContext, AdmittedRefusal};
use fsl_replay_spine::spine::compile::{CompileRequest, CompileUnit};
use fsl_replay_spine::spine::{DependencyInput, EmittedUnit};

use filament_contract_model::NativeJoinBudget;
use fsl_foundation::exec::Exec;
use fsl_package::UseEmissionBudget;
use fsl_replay_certificate_check::execute::{compilation, ReplayRefusal};
use fsl_replay_spine::route::route_exec;

mod frame_selection;
pub use frame_selection::{
    prepare_frame_replay_selection, FrameReplayAssociationReason, FrameReplayPreparationRefusal,
    PreparedFrameReplaySelection,
};

/// Recompile a clause's admitted source with the producer's writer.
#[implements("FR-098-AC-1")]
pub fn recompile(
    request: &fsl_replay_certificate_check::request::ReplayRequest,
    packages: &ModelPackageInput,
    limits: &fsl_replay_base::limits::CallerLimits,
    exec: &Exec<'_>,
) -> Result<fsl_replay_certificate_check::execute::recompile::Recompiled, ReplayRefusal> {
    fsl_replay_certificate_check::execute::recompile::recompile::<UseEmissionBudget>(
        request, packages, limits, exec,
    )
}

/// Compile and emit a package under the supplied stage and replay limits,
/// on the caller's route.
pub fn compile_package(
    request: CompileRequest<'_>,
    exec: &Exec<'_>,
) -> Result<EmittedUnit, ReplayRefusal> {
    compilation::compile_package::<UseEmissionBudget>(request, exec)
}

/// Retain a checked closure from the same source compilation as replay.
pub fn acquire_checked_closure(
    unit: CompileUnit<'_>,
    packages: &ModelPackageInput,
    dependencies: &DependencyInput,
    limits: StageLimits,
    replay_limits: ReplayLimits,
    native: &NativeJoinBudget,
) -> Result<CheckedClosureCompilation, AdmittedRefusal> {
    let exec = route_exec(native.bounds());
    let compiled = recompile_request::<UseEmissionBudget>(
        CompileRequest::new(unit, packages, dependencies, limits, replay_limits),
        &exec,
    )?;
    retain_compiled_closure(
        &compiled.checked,
        compiled.emitted,
        compiled.package,
        native.bounds(),
        native.storage(),
    )
}

/// Compile the request as [`compile_package`] does and return the
/// emitted package together with the [`AdmittedContext`] its check admitted,
/// the package-bound enum key table a contract generator looks keys up in
/// instead of building them (FR-394).
///
/// # Errors
///
/// [`AdmittedRefusal::Package`] for a unit, library or dependency input that
/// does not compile, [`AdmittedRefusal::Resource`] for a stage limit reached
/// or an S1 limit above the reader limit, and [`AdmittedRefusal::Fault`] for
/// a broken FSL invariant.
pub fn compile_admitted(
    request: CompileRequest<'_>,
    native: &NativeJoinBudget,
) -> Result<EmittedUnit<AdmittedContext>, AdmittedRefusal> {
    let exec = route_exec(native.bounds());
    let compiled = recompile_request::<UseEmissionBudget>(request, &exec)?;
    let context = context_of(
        compiled.checked.package(),
        &compiled.package,
        compiled.emitted.package(),
        native,
    )?;
    Ok(compiled.emitted.with_context(context))
}

/// Acquire a source-backed checked closure with its owner-admitted division law.
/// The same selection reaches checking, emission, and the retained executable
/// body; this does not create a bytes-only execution entry.
pub fn acquire_checked_closure_with_integer_division(
    unit: CompileUnit<'_>,
    packages: &ModelPackageInput,
    dependencies: &DependencyInput,
    integer_division: &filament_checked::integer_division::AdmittedIntegerDivision,
    limits: StageLimits,
    replay_limits: ReplayLimits,
    native: &NativeJoinBudget,
) -> Result<CheckedClosureCompilation, AdmittedRefusal> {
    let exec = route_exec(native.bounds());
    let compiled = recompile_request::<UseEmissionBudget>(
        CompileRequest {
            integer_division: Some(integer_division),
            ..CompileRequest::new(unit, packages, dependencies, limits, replay_limits)
        },
        &exec,
    )?;
    retain_compiled_closure(
        &compiled.checked,
        compiled.emitted,
        compiled.package,
        native,
    )
}
