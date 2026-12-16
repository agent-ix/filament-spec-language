// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-201's layer-6 certificate checker over an FR-098 replay request.

use crate::certificate::source::SourcePhase;
use crate::probability_certificate::{
    CompiledProbability, ProbabilityPreparation, ProbabilityRoute,
};
use filament_exact::Cancel;
use fsl_replay_base::certificate::subject::vocabulary::ModelTraceSubject;
use fsl_replay_certificate_check::request::ReplayRequest;
use fsl_replay_certificate_check::{
    probability_certificate::{CertificateRole, ProbabilitySourceLimits},
    probability_certificate_wire::{CertificateCheck, ProbabilityCertificateWireError},
};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;
use std::ops::ControlFlow;

type ProbabilityCertificateStep<'a, 'subject> = SourcePhase<
    (
        &'a ReplayRequest,
        &'a ModelPackageInput,
        &'subject ModelTraceSubject,
        &'a [u8],
        ProbabilitySourceLimits,
        &'a Cancel,
    ),
    CompiledProbability<'a>,
>;

/// Bind the replay request to its claim, source bytes and original limits.
#[implements("FR-201-AC-85", "FR-201-AC-86")]
pub fn check_probability_certificate<'a>(
    step: ProbabilityCertificateStep<'a, '_>,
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
