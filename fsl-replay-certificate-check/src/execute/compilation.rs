// SPDX-License-Identifier: AGPL-3.0-or-later
//! B-11 compilation of supplied replay request units.
use fsl_replay_spine::spine::SourceWriter;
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
pub fn compile_package<W: SourceWriter>(request: CompileRequest<'_>) -> Result<EmittedUnit, ReplayRefusal> {
    Ok(recompile_request::<W>(request)?.emitted)
}

/// The one compile [`compile_package`] and the admission facade both
/// run: the spine over the unit's bytes, keeping the checked unit.
#[doc(hidden)]
pub fn recompile_request<W: SourceWriter>(request: CompileRequest<'_>) -> Result<Recompiled, ReplayRefusal> {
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
    run_spine_with_temporal_selections_and_execution_points::<W>(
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
pub fn acquire_checked_closure<W: SourceWriter>(
    unit: CompileUnit<'_>,
    packages: &ModelPackageInput,
    dependencies: &DependencyInput,
    limits: StageLimits,
    replay_limits: ReplayLimits,
) -> Result<CheckedClosureCompilation, AdmittedRefusal> {
    let compiled = recompile_request::<W>(CompileRequest::new(
        unit,
        packages,
        dependencies,
        limits,
        replay_limits,
    ))?;
    retain_compiled_closure(&compiled.checked, compiled.emitted, compiled.package)
}

use crate::probability_certificate::{CompiledProbability, ProbabilityPreparation, ProbabilitySourceError};

impl<'a> ProbabilityPreparation<'a> {
    /// Run S3 and S4 under the original request. E4 is needed only for
    /// package comparison or the held certificate's structural node IDs.
    pub fn compile<W: SourceWriter>(self) -> Result<CompiledProbability<'a>, ProbabilitySourceError> {
        let checked = spine::check::<W>(
            &self.parsed,
            spine::UnitCheckOptions::new(
                self.package_name.clone(),
                &self.models,
                &DependencyInput::default(),
                self.limits.spine,
                self.cancel,
            ),
        )
        .map_err(|failure| ProbabilitySourceError::Compile(Box::new(failure)))?
        .into_value();
        if self.emitted.is_none() {
            self.check_owner(&checked)?;
        }
        let emission = if self.emitted.is_some() || self.held() {
            Some(spine::package::<W>(&checked, self.limits.spine.package, self.cancel)
                .map_err(|failure| ProbabilitySourceError::Compile(Box::new(failure)))?
                .into_value())
        } else {
            None
        };
        Ok(CompiledProbability { request: self, checked, emission })
    }
}

#[cfg(test)]
pub(crate) mod fixtures {
    use super::*;
    use crate::execute::recompile::{prepare_unit, unit_refusal};
    use fsl_replay_spine::spine::source_fixture::{fixture_check, fixture_package};

    fn compile(request: CompileRequest<'_>) -> Result<Recompiled, ReplayRefusal> {
        let limits = request_limits(
            &request.limits, crate::limits::AccountingLimits::default().0, request.replay_limits,
        )?.spine;
        let unit = request.unit;
        request.dependencies.check_unit_owner(&unit.source).map_err(ReplayRefusal::DependencyInput)?;
        let package = LibraryName::new(unit.package_name).map_err(ReplayRefusal::InvalidPackageName)?;
        let cancel = filament_exact::Cancel::new();
        let (parsed, models) = prepare_unit(
            &unit.source, unit.path, unit.bytes, request.packages, limits, &cancel,
        )?;
        let no_points = spine::StateClauseExecutionPoints::new();
        let checked = fixture_check(
            spine::CheckSubject {
                parsed: &parsed,
                execution_points: Some(request.execution_points.unwrap_or(&no_points)),
            },
            spine::UnitCheckOptions {
                integer_division: request.integer_division.copied(),
                temporal_selections: request.temporal_selections,
                ..spine::UnitCheckOptions::new(
                    package.as_str().to_owned(), &models, request.dependencies, limits, &cancel,
                )
            },
            spine::CheckControls { continue_protocol_refusals: true, ..Default::default() },
        ).map_err(unit_refusal)?.into_value();
        let emitted = fixture_package(
            &checked, request.temporal_selections, limits.package, &cancel,
        ).map_err(unit_refusal)?.into_value();
        Ok(Recompiled {
            checked, emitted, package, packages: request.packages.clone(), model_limits: limits.model,
        })
    }

    pub(crate) fn compile_package(request: CompileRequest<'_>) -> Result<EmittedUnit, ReplayRefusal> {
        Ok(compile(request)?.emitted)
    }

    pub(crate) fn acquire_checked_closure(
        unit: CompileUnit<'_>,
        packages: &ModelPackageInput,
        dependencies: &DependencyInput,
        limits: StageLimits,
        replay_limits: ReplayLimits,
    ) -> Result<CheckedClosureCompilation, AdmittedRefusal> {
        let compiled = compile(CompileRequest::new(unit, packages, dependencies, limits, replay_limits))?;
        retain_compiled_closure(&compiled.checked, compiled.emitted, compiled.package)
    }
}
