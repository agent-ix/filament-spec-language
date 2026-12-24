// SPDX-License-Identifier: AGPL-3.0-or-later
//! Emitting a checked package with its clock selections for the providers.

use filament_exact::Cancel;
use fsl_package::{CheckedPackage, EmitLimits, EmitRequest};
use fsl_package_base::PackageProvision;
use ix_trace_rs::implements;

/// Emit `package`'s source with its clock selections. A package linked from a
/// prepared source owner is an explicit independent operation: it supplies a
/// new caller-owned E4 budget, borrows the retained source captures, and pays its
/// own traversal. A completed remembered emission is still reused.
#[implements("FR-640-AC-16")]
pub(crate) fn emit_selected(
    package: &CheckedPackage,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: EmitLimits,
) -> Result<std::sync::Arc<fsl_package_base::Emission>, fsl_package_base::EmitRefusal> {
    let request = EmitRequest::new(limits).selections(selections);
    if !fsl_package::has_original_source_operation(package) {
        return fsl_package::emit(package, &request);
    }
    if selections.is_empty() && fsl_package::remembered_emission(package).is_some() {
        return fsl_package::emit(package, &EmitRequest::new(limits));
    }
    let cancel = Cancel::new();
    let mut owner = fsl_package::UseEmissionBudget::new(limits, &cancel);
    let mut operation = fsl_package::source_emission_operation(package, &mut owner)?;
    operation.emit(&request)
}

/// The analysis pass of [`emit_selected`], over an explicit independent owner,
/// observing the request's `cancel`.
pub(crate) fn emit_selected_for_analysis(
    package: &CheckedPackage,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: EmitLimits,
    cancel: &Cancel,
) -> fsl_package_base::AnalysisEmission {
    let request = EmitRequest {
        cancel: Some(cancel),
        ..EmitRequest::new(limits).selections(selections)
    };
    if !fsl_package::has_original_source_operation(package) {
        return fsl_package::emit(package, &request.analysis());
    }
    let mut owner = fsl_package::UseEmissionBudget::new(limits, cancel);
    // Bind the result so the operation's borrow of `owner` ends before `owner` drops (E0597).
    let emission = match fsl_package::source_emission_operation(package, &mut owner) {
        Ok(mut operation) => operation.emit(&request.analysis()),
        Err(refusal) => fsl_package_base::AnalysisEmission::Refused(refusal),
    };
    emission
}

/// Build the analysis bytes and dependency closure that a source-route replay
/// checker reads independently. Emission remains on the producer side; the
/// checker receives only this plain-data record.
#[implements("FR-1051-AC-4")]
pub(crate) fn package_provision_for_analysis(
    package: &CheckedPackage,
    selections: &[fsl_package_base::TemporalClockSelection],
    cancel: &Cancel,
    limits: EmitLimits,
) -> Result<PackageProvision, fsl_package::ImportViewRefusal> {
    fsl_package::provide_package(package, selections, limits, cancel)
}
