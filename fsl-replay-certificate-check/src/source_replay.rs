// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source compilation services for retained checker requests. The engine
//! supplies the concrete writer. No check entry takes a writer or operation.

use ix_trace_rs::implements;
use crate::certificate::source::{SourceRequest, SourceResult};
use crate::execute::recompile::{recompile_with_temporal_selections, request_limits};
use crate::spine::{self, DependencyInput, SourceWriter};

impl<T> SourceRequest<'_, T> {
    /// Compile in the producer. Keep refusals in the same envelope so the
    /// checker applies its original cancellation and refusal precedence.
    pub fn compile<W: SourceWriter>(self) -> SourceResult<T> {
        let compiled = self.request.and_then(|request| {
            let limits = request_limits(
                request.stage_limits(),
                request.accounting_limits(),
                self.limits,
            )?;
            let compiled = recompile_with_temporal_selections::<W>(
                &request,
                self.packages,
                &limits,
                self.selections,
            )?;
            Ok((request, limits, compiled))
        });
        SourceResult {
            compiled,
            subject: self.subject,
        }
    }
}

use crate::probability_certificate::{
    CompiledProbability, ProbabilityPreparation, ProbabilitySourceError, ProbabilityWork,
};

impl<'a> ProbabilityPreparation<'a> {
    /// Run S3 and S4 under the original request. E4 is needed only for
    /// package comparison or the held certificate's structural node IDs.
    #[implements("FR-282-AC-20")]
    pub fn compile<W: SourceWriter>(
        mut self,
    ) -> Result<CompiledProbability<'a>, ProbabilitySourceError> {
        let emit = self.emitted.is_some() || self.checked_for_emission.is_some();
        let checked = match self.checked_for_emission.take() {
            Some(checked) => checked,
            None => spine::check::<W>(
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
            .into_value(),
        };
        let emission = if emit {
            Some(
                spine::package::<W>(&checked, self.limits.spine.package, self.cancel)
                    .map_err(|failure| match &failure {
                        fsl_foundation::diagnostic::StageFailure::Refused(refusal)
                            if matches!(refusal.as_ref(), spine::CompileRefusal::Emit(
                                spine::EmitRefusal::SourceUseContextChanged, _
                            )) => ProbabilitySourceError::PackageMismatch,
                        _ => ProbabilitySourceError::Compile(Box::new(failure)),
                    })?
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

impl ProbabilityWork<'_, '_> {
    /// Fill only the slot paired with this exact checker request.
    pub fn compile<W: SourceWriter>(self) {
        *self.reply = Some(self.request.compile::<W>());
    }
}
