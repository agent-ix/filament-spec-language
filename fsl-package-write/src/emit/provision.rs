// SPDX-License-Identifier: AGPL-3.0-or-later
//! The byte evidence a producer offers a source-package check.

use filament_exact::Cancel;
use fsl_package_base::{AnalysisEmission, ClosureProvision, PackageProvision};
use ix_trace_rs::implements;

use super::{
    emit, has_original_source_operation, provide_closure_emissions, source_emission_operation,
    Analysis, CheckedPackage, EmitLimits, EmitRequest, ImportViewRefusal, TemporalClockSelection,
    UseEmissionBudget,
};

/// The analysis emission of `package` under `selections`, with the dependency
/// closure of a complete one: what a source-route checker reads instead of
/// emitting for itself (ADR-043).
///
/// A package linked from a prepared source owner emits within a source
/// operation under a new `limits` budget. The root's reader evidence comes
/// from that same emission, so the root is not emitted a second time.
///
/// # Errors
/// Refuses a dependency of a complete emission that does not emit. A refused
/// root emission is carried in the provision.
#[implements("FR-1051-AC-4")]
pub fn provide_package(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    limits: EmitLimits,
    cancel: &Cancel,
) -> Result<PackageProvision, ImportViewRefusal> {
    let request = EmitRequest::new(limits)
        .selections(selections)
        .cancel(cancel)
        .analysis();
    provide_requested_package(package, &request, cancel)
}

/// Exercise package provision with an injected writer failure.
#[cfg(feature = "test-support")]
pub fn provide_package_with_fault_for_test(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    limits: EmitLimits,
    cancel: &Cancel,
    fault: &impl Fn(&super::CheckedNodeId) -> Option<super::EmitRefusal>,
) -> Result<PackageProvision, ImportViewRefusal> {
    let request = EmitRequest::new(limits)
        .selections(selections)
        .cancel(cancel)
        .analysis()
        .fault(fault);
    provide_requested_package(package, &request, cancel)
}

#[implements("FR-1051-AC-4")]
fn provide_requested_package(
    package: &CheckedPackage,
    request: &EmitRequest<'_, Analysis>,
    cancel: &Cancel,
) -> Result<PackageProvision, ImportViewRefusal> {
    let limits = request.limits;
    let emission = if has_original_source_operation(package) {
        let mut owner = UseEmissionBudget::new(limits, cancel);
        let emission = match source_emission_operation(package, &mut owner) {
            Ok(mut operation) => operation.emit(request),
            Err(refusal) => AnalysisEmission::Refused(refusal),
        };
        emission
    } else {
        emit(package, request)
    };
    let closure = match &emission {
        AnalysisEmission::Complete(root) => ClosureProvision::new(
            provide_closure_emissions(package, limits, None)?,
            root.evidence().clone(),
        ),
        AnalysisEmission::GraphOnly { .. } | AnalysisEmission::Refused(_) => {
            ClosureProvision::default()
        }
    };
    Ok(PackageProvision::new(emission, closure))
}
