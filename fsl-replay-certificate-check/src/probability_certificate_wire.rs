// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-201's layer-6 certificate checker over an FR-098 replay request.

use crate::certificate::source::SourcePhase;
use crate::probability_certificate::{
    CompiledProbability, ProbabilityPreparation, ProbabilityRoute,
};
use crate::{
    CertificateRole, ExactProbabilityCertificateCheck, ModelTraceSubject, ProbabilitySourceError,
    ProbabilitySourceLimits, ReplayRequest,
};
use filament_exact::Cancel;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;
use std::ops::ControlFlow;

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

/// Bind the replay request to its claim, source bytes and original limits.
#[implements("FR-201-AC-85", "FR-201-AC-86")]
pub fn check_probability_certificate<'a>(
    step: SourcePhase<
        (
            &'a ReplayRequest,
            &'a ModelPackageInput,
            &ModelTraceSubject,
            &'a [u8],
            ProbabilitySourceLimits,
            &'a Cancel,
        ),
        CompiledProbability<'a>,
    >,
) -> Result<
    ControlFlow<CertificateCheck, ProbabilityPreparation<'a>>,
    ProbabilityCertificateWireError,
> {
    match step {
        SourcePhase::Input((request, packages, subject, certificate, limits, cancel)) => {
            prepare_probability_certificate(request, packages, subject, certificate, limits, cancel)
                .map(ControlFlow::Continue)
        }
        SourcePhase::Compiled(compiled) => Ok(crate::probability_certificate::check_recompiled(
            compiled,
            ProbabilityRoute::Wire,
        )?),
    }
}

fn prepare_probability_certificate<'a>(
    request: &'a ReplayRequest,
    packages: &'a ModelPackageInput,
    subject: &ModelTraceSubject,
    certificate: &'a [u8],
    mut limits: ProbabilitySourceLimits,
    cancel: &'a Cancel,
) -> Result<
    crate::probability_certificate::ProbabilityPreparation<'a>,
    ProbabilityCertificateWireError,
> {
    limits.expansion = subject.expansion;
    let item = request.obligation_identity();
    let prepared = crate::probability_certificate::prepare_package(
        &fsl_cst::ParserContext::new(),
        request.package().bytes(),
        Some(request.package_name()),
        crate::probability_certificate::ProbabilityInputs {
            route: ProbabilityRoute::Wire,
            provision: request.byte_provision(),
            packages,
            item,
            initial: subject.initial.clone(),
            universes: subject.universes.clone(),
            certificate,
            role: CertificateRole::Claim,
        },
        limits,
        cancel,
    )?;
    Ok(prepared)
}
