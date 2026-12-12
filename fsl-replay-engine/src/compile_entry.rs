// SPDX-License-Identifier: AGPL-3.0-or-later
//! The compile entries: [`compile_package`], [`compile_admitted`] and the
//! checked-closure acquisition, each over the one spine recompile replay runs.

use fsl_replay_certificate_check::execute::compilation::recompile_request;
use fsl_replay_spine::spine::lifecycle::EmittedUnitExt as _;
use fsl_semantics::model::intake::ModelPackageInput;

use fsl_replay_spine::admitted::{context_of, AdmittedContext, AdmittedRefusal};
use fsl_replay_spine::application::{retain_compiled_closure, CheckedClosureCompilation};
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_spine::spine::compile::{CompileRequest, CompileUnit};
use fsl_replay_base::limits::spine_limits::StageLimits;
use fsl_replay_spine::spine::{DependencyInput, EmittedUnit};

pub use fsl_replay_certificate_check::execute::compilation::{compile_package, acquire_checked_closure};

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
) -> Result<EmittedUnit<AdmittedContext>, AdmittedRefusal> {
    let compiled = recompile_request(request)?;
    let context = context_of(
        compiled.checked.package(),
        &compiled.package,
        compiled.emitted.package(),
    )
    .map_err(AdmittedRefusal::Fault)?;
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
) -> Result<CheckedClosureCompilation, AdmittedRefusal> {
    let compiled = recompile_request(CompileRequest {
        integer_division: Some(integer_division),
        ..CompileRequest::new(unit, packages, dependencies, limits, replay_limits)
    })?;
    retain_compiled_closure(&compiled.checked, compiled.emitted, compiled.package)
}
