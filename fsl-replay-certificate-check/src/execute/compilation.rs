// SPDX-License-Identifier: AGPL-3.0-or-later
//! B-11 compilation of supplied replay request units.
use crate::execute::recompile::{compile_unit, request_limits, Recompiled, SpineUnit, UnitInputs};
use crate::execute::ReplayRefusal;
use crate::limits::spine_limits::StageLimits;
use crate::spine::compile::{CompileRequest, CompileUnit};
use crate::spine::{self, EmittedUnit};
use fsl_foundation::exec::Exec;
use fsl_replay_spine::spine::DependencyInputExt as _;
use fsl_replay_spine::spine::SourceWriter;
use fsl_semantics::library::LibraryName;

#[cfg(feature = "test-support")]
thread_local! {
    static COMPILE_REQUESTS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Read the number of compile requests submitted on this test thread, including early refusals.
#[cfg(feature = "test-support")]
pub fn compile_request_count() -> u64 {
    COMPILE_REQUESTS.with(std::cell::Cell::get)
}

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
pub fn compile_package<W: SourceWriter>(
    request: CompileRequest<'_>,
    exec: &Exec<'_>,
) -> Result<EmittedUnit, ReplayRefusal> {
    Ok(recompile_request::<W>(request, exec)?.0.emitted)
}

/// The one compile [`compile_package`] and the admission facade both
/// run: the spine over the unit's bytes, keeping the checked unit.
#[doc(hidden)]
pub fn recompile_request<W: SourceWriter>(
    request: CompileRequest<'_>,
    exec: &Exec<'_>,
) -> Result<(Recompiled, StageLimits), ReplayRefusal> {
    #[cfg(feature = "test-support")]
    COMPILE_REQUESTS.with(|requests| requests.set(requests.get().saturating_add(1)));
    with_inputs(request, *exec.bounds().limits(), |inputs| {
        compile_unit(
            inputs,
            |subject, options| spine::check_for_continuation::<W>(subject, options, None),
            spine::package_with_temporal_selections::<W>,
            exec,
        )
    })
}

fn with_inputs(
    request: CompileRequest<'_>,
    value: filament_exact::ValueLimits,
    compile: impl FnOnce(UnitInputs<'_>) -> Result<Recompiled, ReplayRefusal>,
) -> Result<(Recompiled, StageLimits), ReplayRefusal> {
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
    let admitted = request_limits(&limits, value, replay_limits)?;
    dependencies
        .check_unit_owner(&source)
        .map_err(ReplayRefusal::DependencyInput)?;
    let package = LibraryName::new(package_name).map_err(ReplayRefusal::InvalidPackageName)?;
    let no_points = spine::StateClauseExecutionPoints::new();
    let compiled = compile(UnitInputs {
        unit: SpineUnit {
            identity: &source,
            package: &package,
            path,
            bytes,
        },
        packages,
        dependencies,
        execution_points: execution_points.unwrap_or(&no_points),
        temporal_selections,
        integer_division: integer_division.copied(),
        limits: admitted.spine,
    })?;
    Ok((compiled, limits))
}

#[cfg(test)]
pub(crate) mod fixtures {
    use super::*;
    use fsl_replay_spine::spine::source_fixture::{fixture_continuation, fixture_package};

    pub(crate) fn compile(request: CompileRequest<'_>) -> Result<Recompiled, ReplayRefusal> {
        let root = crate::exec_fixture::Root::new();
        let exec = root.exec();
        with_inputs(request, *exec.bounds().limits(), |inputs| {
            compile_unit(inputs, fixture_continuation, fixture_package, &exec)
        })
        .map(|(compiled, _)| compiled)
    }

    pub(crate) fn compile_package(
        request: CompileRequest<'_>,
    ) -> Result<EmittedUnit, ReplayRefusal> {
        Ok(compile(request)?.emitted)
    }
}
