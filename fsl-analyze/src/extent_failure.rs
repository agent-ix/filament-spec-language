// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared classification of subject extent failures for the in-process engines.

use filament_semantic_value::catalog::CatalogCode;
use fsl_semantics::family::ClassifyFailure;
use ix_trace_rs::implements;

/// The classification shared by exact and timed subject-building routes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ExtentFailureDisposition {
    /// A subject extent walk reached its configured resource bound.
    ResourceExhausted,
    /// The extent walk encountered a broken checked-model invariant.
    Failed(CatalogCode),
}

/// Classify the two distinct ways an extent walk can stop (FR-203-AC-2).
#[implements("FR-203-AC-2")]
pub(crate) fn classify_extent_failure(failure: &ClassifyFailure) -> ExtentFailureDisposition {
    match failure {
        ClassifyFailure::Limit(_) => ExtentFailureDisposition::ResourceExhausted,
        ClassifyFailure::Fault(fault) => ExtentFailureDisposition::Failed(fault.catalog_code()),
    }
}
