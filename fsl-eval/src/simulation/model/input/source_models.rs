// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evaluation boundary for the reader-owned original source availability.

use super::*;
pub(super) use fsl_package_read::source_model_availability::UnavailableSourceModels;
use fsl_package_read::source_model_read::SourceModelInputReadError;
use ix_trace_rs::implements;

impl From<SourceModelInputReadError> for PendingPackageForm {
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn from(original: SourceModelInputReadError) -> Self {
        match original {
            SourceModelInputReadError::Source(fault) => Self::SourceModel(fault),
            SourceModelInputReadError::Preparation(stop) => Self::Preparation(stop),
        }
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub(super) fn dense_failure(
    original: fsl_package_read::BareTimedModelFailure,
) -> PendingPackageForm {
    use fsl_package_read::BareTimedModelFailure;
    match original {
        BareTimedModelFailure::SourceInput(original) => original.into(),
        BareTimedModelFailure::Stopped(original) => {
            PendingPackageForm::Preparation(original.into())
        }
        BareTimedModelFailure::Selection(original) => PendingPackageForm::World(*original),
        BareTimedModelFailure::Operation(original) => PendingPackageForm::Probabilistic(original),
        BareTimedModelFailure::Unread(node) => PendingPackageForm::Form {
            form: UnreadModelForm::TimedModel,
            node,
        },
        BareTimedModelFailure::MultiplePreconditions { node, count } => {
            PendingPackageForm::MultipleTimedPreconditions { node, count }
        }
        BareTimedModelFailure::MultiplePostconditions { node, count } => {
            PendingPackageForm::MultipleTimedPostconditions { node, count }
        }
    }
}

#[cfg(test)]
mod task_lookup_tests;
#[cfg(test)]
mod timed_availability_tests;
