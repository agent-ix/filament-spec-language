// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evaluation boundary for the reader-owned original source availability.

use super::PendingPackageForm;
pub(super) use fsl_package_read::source_model_availability::UnavailableSourceModels;
use fsl_package_read::source_model_read::SourceModelInputReadError;
use ix_trace_rs::implements;

impl From<SourceModelInputReadError> for PendingPackageForm {
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn from(original: SourceModelInputReadError) -> Self {
        match original {
            SourceModelInputReadError::Source(fault) => Self::SourceModel(Box::new(fault)),
            SourceModelInputReadError::Preparation(stop) => Self::Preparation(Box::new(stop)),
        }
    }
}

#[cfg(test)]
mod task_lookup_tests;
#[cfg(test)]
mod timed_availability_tests;
