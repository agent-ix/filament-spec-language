// SPDX-License-Identifier: AGPL-3.0-or-later
//! External consumer compile surface for the FR-127 SMT proof handoff.

use fsl_replay::{
    settle_smt_proof, CertificateCheckLimits, CertificateRequest, SmtProofBasis,
    SmtProofCertificate, SmtProofOutcome, TerminalValue,
};

/// Compile the names and call used by a downstream SMT backend adapter.
pub fn settle(
    request: &CertificateRequest<'_>,
    outcome: &SmtProofOutcome,
    limits: &CertificateCheckLimits,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) {
    let _: SmtProofBasis = outcome.basis;
    let _: Option<&SmtProofCertificate> = outcome.certificate.as_ref();
    let _settle_with_inferred_output_owner = |output_owner: &mut _| -> Option<TerminalValue> {
        settle_smt_proof(request, outcome, limits, output_owner, ctx).ok()
    };
}
