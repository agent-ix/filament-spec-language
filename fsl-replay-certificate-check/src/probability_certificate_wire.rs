// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-201's layer-6 certificate checker over an FR-098 replay request.

use crate::{
    check_probability_certificate_package, CertificateRole, ExactProbabilityCertificateCheck,
    ModelTraceSubject, ProbabilityPackageRequest, ProbabilitySourceError, ProbabilitySourceLimits,
    ReplayRequest,
};
use filament_exact::Cancel;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

/// The result of checking a probability certificate for an admitted request.
///
/// This is the same result type as the checker core, including the typed
/// `NoInitialState` and `NoInstance` outcomes.
pub type CertificateCheck = ExactProbabilityCertificateCheck;

/// Source recompile, subject admission, or certificate checking refused.
#[derive(Debug, thiserror::Error)]
pub enum ProbabilityCertificateWireError {
    /// Source recompile, subject admission, or certificate checking refused.
    #[error(transparent)]
    Check(#[from] ProbabilitySourceError),
}

/// Recompile the checked package and independently check a probability
/// certificate over `subject` (ADR-028 CE-2, FR-201).
///
/// The request's canonical obligation identity selects the claim. Its byte
/// provision supplies the source and model documents; the subject supplies
/// the initial states, universes and expansion bound. The checker builds its
/// own model system and does not use analyzer output.
///
/// # Errors
///
/// The caller supplies a decoded replay request. The `Check` error preserves
/// source, subject and checker refusals, including `RequiresBound` and
/// conflicting identity.
#[implements("FR-201-AC-85", "FR-201-AC-86")]
pub fn check_probability_certificate(
    request: ReplayRequest,
    packages: &ModelPackageInput,
    subject: &ModelTraceSubject,
    certificate: &[u8],
    mut limits: ProbabilitySourceLimits,
    cancel: &Cancel,
) -> Result<CertificateCheck, ProbabilityCertificateWireError> {
    limits.expansion = subject.expansion;
    let item = request.obligation_identity();
    let checked = check_probability_certificate_package(
        &fsl_cst::ParserContext::new(),
        ProbabilityPackageRequest {
            package: request.package().bytes(),
            package_name: Some(request.package_name()),
            provision: request.byte_provision(),
            packages,
            item: &item,
            initial: subject.initial.clone(),
            universes: subject.universes.clone(),
            certificate,
            role: CertificateRole::Claim,
        },
        limits,
        cancel,
    )?;
    Ok(checked)
}
