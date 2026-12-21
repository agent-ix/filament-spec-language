// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared classification of subject extent failures for the in-process engines.

use filament_semantic_value::catalog::CatalogCode;
use fsl_semantics::family::ClassifyFailure;
use ix_trace_rs::implements;

/// The classification shared by exact and timed subject-building routes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExtentFailureDisposition {
    /// A subject extent walk reached its configured resource bound.
    ResourceExhausted,
    /// The extent walk encountered a broken checked-model invariant.
    Failed(CatalogCode),
    /// The route's bounds stopped the walk: the stop is the caller's, never a
    /// classification of the subject.
    Stopped(filament_exact::Stop),
}

/// Classify the two distinct ways an extent walk can stop (FR-203-AC-2).
#[implements("FR-203-AC-2")]
pub fn classify_extent_failure(failure: &ClassifyFailure) -> ExtentFailureDisposition {
    match failure {
        ClassifyFailure::Limit(_) => ExtentFailureDisposition::ResourceExhausted,
        ClassifyFailure::Fault(fault) => ExtentFailureDisposition::Failed(fault.catalog_code()),
        ClassifyFailure::Stopped(stop) => ExtentFailureDisposition::Stopped(stop.clone()),
    }
}
