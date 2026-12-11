// SPDX-License-Identifier: AGPL-3.0-or-later
//! Emitting a checked package with its clock selections for the providers.

use filament_exact::Cancel;
use fsl_package::{CheckedPackage, EmitLimits, EmitRequest};

/// Emit `package`'s source with its clock selections. A package linked from a
/// prepared source owner is an explicit independent operation: it supplies a
/// new caller-owned E4 budget, borrows the retained source captures, and pays its
/// own traversal. A completed remembered emission is still reused.
pub(crate) fn emit_selected(
    package: &CheckedPackage,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: EmitLimits,
) -> Result<fsl_package_base::Emission, fsl_package_base::EmitRefusal> {
    let request = EmitRequest::new(limits).selections(selections);
    if !package.has_original_source_operation() {
        return fsl_package::emit(package, &request);
    }
    if selections.is_empty() && package.remembered_emission().is_some() {
        return fsl_package::emit(package, &EmitRequest::new(limits));
    }
    let cancel = Cancel::new();
    let mut owner = fsl_package::UseEmissionBudget::new(limits, &cancel);
    let mut operation = package.source_emission_operation(&mut owner)?;
    operation.emit(&request)
}

/// The analysis pass of [`emit_selected`], over an explicit independent owner.
pub(crate) fn emit_selected_for_analysis(
    package: &CheckedPackage,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: EmitLimits,
) -> fsl_package_base::AnalysisEmission {
    let request = EmitRequest::new(limits).selections(selections);
    if !package.has_original_source_operation() {
        return fsl_package::emit(package, &request.analysis());
    }
    let cancel = Cancel::new();
    let mut owner = fsl_package::UseEmissionBudget::new(limits, &cancel);
    // Bind the result so the operation's borrow of `owner` ends before `owner` drops (E0597).
    let emission = match package.source_emission_operation(&mut owner) {
        Ok(mut operation) => operation.emit(&request.analysis()),
        Err(refusal) => fsl_package_base::AnalysisEmission::Refused(refusal),
    };
    emission
}
