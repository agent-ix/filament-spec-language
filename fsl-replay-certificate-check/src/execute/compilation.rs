// SPDX-License-Identifier: AGPL-3.0-or-later
//! B-11 compilation of supplied replay request units.
use crate::execute::recompile::{compile_unit, request_limits, Recompiled, SpineUnit, UnitInputs};
use crate::execute::ReplayRefusal;
use crate::spine::compile::{CompileRequest, CompileUnit};
use crate::spine::{self, EmittedUnit};
use crate::{
    admitted::AdmittedRefusal, application::retain_compiled_closure,
    application::CheckedClosureCompilation, bounds::ReplayLimits, spine::DependencyInput,
    StageLimits,
};
use fsl_replay_spine::spine::DependencyInputExt as _;
use fsl_replay_spine::spine::SourceWriter;
use fsl_semantics::library::LibraryName;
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
pub fn compile_package<W: SourceWriter>(
    request: CompileRequest<'_>,
) -> Result<EmittedUnit, ReplayRefusal> {
    Ok(recompile_request::<W>(request)?.emitted)
}

/// The one compile [`compile_package`] and the admission facade both
/// run: the spine over the unit's bytes, keeping the checked unit.
#[doc(hidden)]
pub fn recompile_request<W: SourceWriter>(
    request: CompileRequest<'_>,
) -> Result<Recompiled, ReplayRefusal> {
    with_inputs(request, |inputs| {
        compile_unit(
            inputs,
            |subject, options| spine::check_for_continuation::<W>(subject, options, None),
            spine::package_with_temporal_selections::<W>,
        )
    })
}

fn with_inputs(
    request: CompileRequest<'_>,
    compile: impl FnOnce(UnitInputs<'_>) -> Result<Recompiled, ReplayRefusal>,
) -> Result<Recompiled, ReplayRefusal> {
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
    compile(UnitInputs {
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
        limits: limits.spine,
    })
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

use crate::probability_certificate::{
    CompiledProbability, ProbabilityPreparation, ProbabilitySourceError,
};

impl<'a> ProbabilityPreparation<'a> {
    /// Run S3 and S4 under the original request. E4 is needed only for
    /// package comparison or the held certificate's structural node IDs.
    pub fn compile<W: SourceWriter>(
        self,
    ) -> Result<CompiledProbability<'a>, ProbabilitySourceError> {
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
            Some(
                spine::package::<W>(&checked, self.limits.spine.package, self.cancel)
                    .map_err(|failure| ProbabilitySourceError::Compile(Box::new(failure)))?
                    .into_value(),
            )
        } else {
            None
        };
        Ok(CompiledProbability {
            request: self,
            checked,
            emission,
        })
    }
}

#[cfg(test)]
pub(crate) mod fixtures {
    use super::*;
    use fsl_replay_spine::spine::source_fixture::{fixture_continuation, fixture_package};

    fn compile(request: CompileRequest<'_>) -> Result<Recompiled, ReplayRefusal> {
        with_inputs(request, |inputs| {
            compile_unit(inputs, fixture_continuation, fixture_package)
        })
    }

    pub(crate) fn compile_package(
        request: CompileRequest<'_>,
    ) -> Result<EmittedUnit, ReplayRefusal> {
        Ok(compile(request)?.emitted)
    }

    pub(crate) fn acquire_checked_closure(
        unit: CompileUnit<'_>,
        packages: &ModelPackageInput,
        dependencies: &DependencyInput,
        limits: StageLimits,
        replay_limits: ReplayLimits,
    ) -> Result<CheckedClosureCompilation, AdmittedRefusal> {
        let compiled = compile(CompileRequest::new(
            unit,
            packages,
            dependencies,
            limits,
            replay_limits,
        ))?;
        retain_compiled_closure(&compiled.checked, compiled.emitted, compiled.package)
    }
}
