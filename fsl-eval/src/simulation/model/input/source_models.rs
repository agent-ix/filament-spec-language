// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evaluation boundary for the reader-owned original source availability.

use super::*;
pub(super) use fsl_package_read::source_model_availability::UnavailableSourceModels;
use fsl_package_read::source_model_read::SourceModelInputReadError;

impl From<SourceModelInputReadError> for PendingPackageForm {
    fn from(original: SourceModelInputReadError) -> Self {
        match original {
            SourceModelInputReadError::Source(fault) => Self::SourceModel(fault),
            SourceModelInputReadError::Preparation(stop) => Self::Preparation(stop),
        }
    }
}

#[cfg(test)]
mod task_lookup_tests;
