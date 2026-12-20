// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original front-end inputs before a position query runs S3.

use std::sync::Arc;

use filament_exact::{Bounds, Cancel, StorageBudget};
use fsl_foundation::budget::OutputAdmissionLimits;
use fsl_foundation::diagnostic::{StageFailure, Staged};
use fsl_foundation::Source;
use fsl_package_base::TemporalClockSelection;
use fsl_semantics::check::AuthoringObservation;

use super::{
    check_for_authoring, AdmittedModels, CheckSubject, CheckedUnit, FrontEndFailure,
    ParsedUnitSource, SourceWriter, UnitCheckOptions,
};
use crate::spine::{DependencyInput, SpineLimits, StateClauseExecutionPoints};
use crate::AdmittedIntegerDivision;

/// Owned stage inputs from the existing command or front-end admission.
#[derive(Debug)]
pub struct PositionCheckOptions {
    /// The admitted package name used by S3.
    pub package_name: String,
    /// The effective caller's stage limits.
    pub limits: SpineLimits,
    /// The caller's effective accounting work allowance for the answer.
    pub output_work_units: u64,
    /// The same value bounds and cancellation handle used while preparing
    /// these inputs.
    pub bounds: Bounds,
    /// The live storage owner S3 draws on.
    pub storage: StorageBudget,
    /// The exact caller-admitted integer division law, if supplied.
    pub integer_division: Option<AdmittedIntegerDivision>,
    /// The caller's accepted execution points, if supplied.
    pub execution_points: Option<StateClauseExecutionPoints>,
    /// The exact clock selections read by S3.
    pub temporal_selections: Vec<TemporalClockSelection>,
}

/// An immutable, source-bound position subject prior to semantic checking.
#[derive(Debug)]
pub struct PreparedPositionInputs {
    source: Source,
    cancel: Cancel,
    limits: OutputAdmissionLimits,
    preparation: Preparation,
}

#[derive(Debug)]
enum Preparation {
    Unit(Box<PreparedUnit>),
    SourceRefusal(Arc<FrontEndFailure>),
    WithoutView,
}

#[derive(Debug)]
struct PreparedUnit {
    parsed: ParsedUnitSource,
    models: AdmittedModels,
    dependencies: DependencyInput,
    options: PositionCheckOptions,
}

impl PreparedPositionInputs {
    /// Retain the original CST, forms, held extensions and selected inputs.
    pub fn admitted(
        parsed: ParsedUnitSource,
        models: AdmittedModels,
        dependencies: DependencyInput,
        options: PositionCheckOptions,
    ) -> Self {
        Self {
            source: parsed.source().clone(),
            cancel: options.bounds.cancel().clone(),
            limits: OutputAdmissionLimits {
                work_units: options.output_work_units,
                output_bytes: options.limits.package.output_bytes,
            },
            preparation: Preparation::Unit(Box::new(PreparedUnit {
                parsed,
                models,
                dependencies,
                options,
            })),
        }
    }

    /// Retain an admitted primary source with its original pre-S3 stop.
    pub fn refused(
        source: Source,
        failure: FrontEndFailure,
        limits: OutputAdmissionLimits,
        cancel: Cancel,
    ) -> Self {
        Self {
            source,
            cancel,
            limits,
            preparation: Preparation::SourceRefusal(Arc::new(failure)),
        }
    }

    /// Retain a source that has no FSL unit position view.
    pub fn without_view(source: Source, limits: OutputAdmissionLimits, cancel: Cancel) -> Self {
        Self {
            source,
            cancel,
            limits,
            preparation: Preparation::WithoutView,
        }
    }

    /// Borrow the exact prepared primary source.
    pub fn source(&self) -> &Source {
        &self.source
    }

    /// Borrow the original S1 CST when the preparation admitted an FSL unit.
    pub fn syntax(&self) -> Option<&fsl_cst::ParsedSource> {
        match &self.preparation {
            Preparation::Unit(prepared) => Some(prepared.parsed.syntax()),
            Preparation::SourceRefusal(_) | Preparation::WithoutView => None,
        }
    }

    /// Borrow the original operation's cancellation handle.
    pub fn cancel(&self) -> &Cancel {
        &self.cancel
    }

    /// Read the original request's position answer limits.
    pub fn output_limits(&self) -> OutputAdmissionLimits {
        self.limits
    }

    /// Run the existing checker once over admitted inputs with a live observer.
    pub fn check_for_authoring<W: SourceWriter>(
        &self,
        observation: &AuthoringObservation,
    ) -> Result<Option<Staged<CheckedUnit>>, Arc<FrontEndFailure>> {
        if let Some(cause) = self.cancel.cause() {
            return Err(Arc::new(StageFailure::Cancelled(cause)));
        }
        let prepared = match &self.preparation {
            Preparation::Unit(prepared) => prepared,
            Preparation::SourceRefusal(failure) => return Err(Arc::clone(failure)),
            Preparation::WithoutView => return Ok(None),
        };
        let mut options = UnitCheckOptions::new(
            prepared.options.package_name.clone(),
            &prepared.models,
            &prepared.dependencies,
            prepared.options.limits,
            &prepared.options.bounds,
            &prepared.options.storage,
        );
        options.integer_division = prepared.options.integer_division;
        options.temporal_selections = &prepared.options.temporal_selections;
        check_for_authoring::<W>(
            CheckSubject {
                parsed: &prepared.parsed,
                execution_points: prepared.options.execution_points.as_ref(),
            },
            options,
            observation,
        )
        .map(Some)
        .map_err(Arc::new)
    }
}
