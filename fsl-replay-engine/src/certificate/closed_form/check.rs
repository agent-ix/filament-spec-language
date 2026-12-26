// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admit the closed-form source request before independent recomputation.

use crate::certificate::source::{Compilation, SourcePhase, SourceRequest, SourceResult};
use fsl_eval::context::EvalContext;
use fsl_replay_certificate_check::certificate::closed_form::{
    check::{self, CertificateRefusal, ClaimTriple, ClosedFormResult},
    recompute::ClosedFormCheck,
};
use fsl_replay_certificate_check::execute::recompile::request_limits;
use fsl_replay_certificate_check::request::ReplayRequest;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;
use std::ops::ControlFlow;

/// The exact claim and certificate associated with a source request.
pub struct ClosedFormInput<'a> {
    compilation: Compilation,
    claim: &'a ClaimTriple,
    result: &'a ClosedFormResult,
    ctx: &'a EvalContext<'a>,
}

impl AsRef<Compilation> for ClosedFormInput<'_> {
    fn as_ref(&self) -> &Compilation {
        &self.compilation
    }
}

/// Validate the obligation before paying for source compilation.
#[implements("FR-201-AC-87")]
fn prepare_closed_form<'a>(
    request: ReplayRequest,
    packages: &'a ModelPackageInput,
    item: &fsl_package_base::ObligationIdentity,
    claim: &'a ClaimTriple,
    result: &'a ClosedFormResult,
    ctx: &'a EvalContext<'a>,
) -> Result<SourceRequest<'a, ClosedFormInput<'a>>, CertificateRefusal> {
    let claim_identity = fsl_package_base::ObligationIdentity::from_claim_occurrence(claim)
        .map_err(CertificateRefusal::ObligationIdentity)?;
    if item != &result.originating_obligation || result.originating_obligation != claim_identity {
        return Err(CertificateRefusal::ObligationIdentityMismatch {
            item: item.clone(),
            result: result.originating_obligation.clone(),
            claim: claim_identity,
        });
    }
    let limits = request_limits(
        request.stage_limits(),
        request.value_limits(),
        request.limits(),
    )
    .map_err(CertificateRefusal::Recompile)?;
    Ok(SourceRequest {
        packages,
        selections: &[],
        bounds: ctx.bounds(),
        subject: ClosedFormInput {
            compilation: (request, limits),
            claim,
            result,
            ctx,
        },
    })
}

type ClosedFormStep<'a> = SourcePhase<
    (
        ReplayRequest,
        &'a ModelPackageInput,
        &'a fsl_package_base::ObligationIdentity,
        &'a ClaimTriple,
        &'a ClosedFormResult,
        &'a EvalContext<'a>,
    ),
    SourceResult<ClosedFormInput<'a>>,
>;

/// Read the recompiled task set and independently check the evidence in exact rationals.
#[implements("FR-248-AC-1", "FR-201-AC-87")]
pub fn check_closed_form<'a>(
    step: ClosedFormStep<'a>,
) -> Result<ControlFlow<ClosedFormCheck, SourceRequest<'a, ClosedFormInput<'a>>>, CertificateRefusal>
{
    match step {
        SourcePhase::Input((request, packages, item, claim, result, ctx)) => {
            prepare_closed_form(request, packages, item, claim, result, ctx)
                .map(ControlFlow::Continue)
        }
        SourcePhase::Compiled(source) => check_task_set(source).map(ControlFlow::Break),
    }
}

#[implements("FR-248-AC-1")]
fn check_task_set(
    source: SourceResult<ClosedFormInput<'_>>,
) -> Result<ClosedFormCheck, CertificateRefusal> {
    let ClosedFormInput {
        claim, result, ctx, ..
    } = source.subject;
    let recompiled = source.compiled.map_err(CertificateRefusal::Recompile)?;
    let checked = recompiled.checked.package();
    let schedule = match check::CheckedSchedule::from_checked(checked, claim, ctx) {
        Ok(schedule) => schedule?,
        Err(stop) => {
            return Ok(match ctx.portable_stop(stop, None) {
                Ok(record) => ClosedFormCheck::Stopped(record),
                Err(not_a_stop) => ClosedFormCheck::Kernel(not_a_stop.0),
            });
        }
    };
    Ok(schedule.recompute(&result.outcome, ctx))
}
