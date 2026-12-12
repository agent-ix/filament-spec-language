// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer integration for checked protocol projection (FR-570).

use filament_contract_model::CheckedPackageV2;
use filament_exact::Cancel;
use fsl_replay::protocol_analysis::{protocol_premises_from_view, GlobalStructure, RunBudget};
use ix_trace_rs::implements;

use super::{ProjectionOutcome, ProjectionRefusal, ProjectionRequest};

/// Project the protocol onto a role (FR-570).
///
/// # Errors
///
/// [`ProjectionRefusal`] for a request the engine refuses at admission or if
/// the caller cancels while the run is charging its work budget.
#[implements("FR-276-AC-7")]
pub fn project(
    package: &CheckedPackageV2,
    request: ProjectionRequest,
    cancel: &Cancel,
) -> Result<ProjectionOutcome, ProjectionRefusal> {
    project_accounted(package, request, cancel, &mut |_| {})
}

#[implements("FR-621-AC-37")]
#[implements("FR-276-AC-7")]
pub(crate) fn project_accounted(
    package: &CheckedPackageV2,
    request: ProjectionRequest,
    cancel: &Cancel,
    capture: &mut dyn FnMut(RunBudget),
) -> Result<ProjectionOutcome, ProjectionRefusal> {
    fsl_engine_protocol::protocol_analysis::project::project_accounted(
        package,
        request,
        cancel,
        capture,
        &mut GlobalStructure::from_package_with_cancel,
        protocol_premises_from_view,
    )
}
