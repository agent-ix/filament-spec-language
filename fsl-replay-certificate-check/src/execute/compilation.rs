// SPDX-License-Identifier: AGPL-3.0-or-later
//! B-11 compilation of supplied replay request units.
use fsl_replay_spine::spine::DependencyInputExt as _;
use fsl_semantics::library::LibraryName;
use crate::spine::compile::{CompileRequest, CompileUnit};
use crate::execute::recompile::{
    request_limits, run_spine_with_temporal_selections_and_execution_points, Recompiled, SpineUnit,
};
use crate::execute::ReplayRefusal;
use crate::spine::{self, EmittedUnit};
use crate::{application::retain_compiled_closure, application::CheckedClosureCompilation, admitted::AdmittedRefusal, spine::DependencyInput, bounds::ReplayLimits, StageLimits};
use fsl_semantics::model::intake::ModelPackageInput;

/// Compile the supplied unit through the spine's parse, select, check and
/// emit stages that the replay facade recompiles through,
/// and return the emitted package.
///
/// # Errors
///
/// The replay recompile's: [`ReplayRefusal::Recompile`] with the stage's
/// catalog code for a source that does not compile,
/// [`ReplayRefusal::DependencyInput`] for a library that shares the unit's
/// owner, and [`ReplayRefusal::LimitAboveReader`] for an S1 limit above the
/// reader limit.
pub fn compile_package(request: CompileRequest<'_>) -> Result<EmittedUnit, ReplayRefusal> {
    Ok(recompile_request(request)?.emitted)
}

/// The one compile [`compile_package`] and the admission facade both
/// run: the spine over the unit's bytes, keeping the checked unit.
#[doc(hidden)]
pub fn recompile_request(request: CompileRequest<'_>) -> Result<Recompiled, ReplayRefusal> {
    let CompileRequest {
        unit:
            CompileUnit {
                source,
                package_name,
                path,
                bytes,
            },
        packages,
        dependencies,
        execution_points,
        temporal_selections,
        integer_division,
        limits,
        replay_limits,
    } = request;
    let limits = request_limits(
        &limits,
        crate::limits::AccountingLimits::default().0,
        replay_limits,
    )?;
    dependencies
        .check_unit_owner(&source)
        .map_err(ReplayRefusal::DependencyInput)?;
    let package = LibraryName::new(package_name).map_err(ReplayRefusal::InvalidPackageName)?;
    let no_points = spine::StateClauseExecutionPoints::new();
    run_spine_with_temporal_selections_and_execution_points(
        SpineUnit {
            identity: &source,
            package: &package,
            path,
            bytes,
        },
        packages,
        dependencies,
        execution_points.unwrap_or(&no_points),
        temporal_selections,
        integer_division.copied(),
        None,
        limits.spine,
    )
}

/// Acquire and retain the checked closure from the one shared compilation path.
pub fn acquire_checked_closure(
    unit: CompileUnit<'_>,
    packages: &ModelPackageInput,
    dependencies: &DependencyInput,
    limits: StageLimits,
    replay_limits: ReplayLimits,
) -> Result<CheckedClosureCompilation, AdmittedRefusal> {
    let compiled = recompile_request(CompileRequest::new(
        unit,
        packages,
        dependencies,
        limits,
        replay_limits,
    ))?;
    retain_compiled_closure(&compiled.checked, compiled.emitted, compiled.package)
}
