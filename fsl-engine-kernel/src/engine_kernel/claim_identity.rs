// SPDX-License-Identifier: AGPL-3.0-or-later
//! A probabilistic claim's request-item identity, read by the exact adapter
//! and by EN-4 (FR-1051 P-5).

use fsl_package_base::ObligationIdentity;
use fsl_replay_base::proof_result::certificate_refusals::ExactProbabilityGraphError;
use ix_trace_rs::implements;

/// The claim's request-item identity: its occurrence node, no model, and its
/// occurrence ordinal, which must fit a `u32`.
///
/// # Errors
/// `ClaimNotBound` for an unassembled claim; `ClaimIdentity` with
/// `ClaimOrdinalOutOfRange` for an ordinal past `u32::MAX`.
#[implements("FR-201-AC-87")]
pub fn claim_identity(
    claim: fsl_semantics::source::ClaimRef<'_>,
) -> Result<ObligationIdentity, ExactProbabilityGraphError> {
    let occurrence = claim
        .claim()
        .occurrence()
        .ok_or(ExactProbabilityGraphError::ClaimNotBound)?;
    let ordinal = occurrence.origin().ordinal();
    let ordinal = u32::try_from(ordinal).map_err(|_| {
        ExactProbabilityGraphError::ClaimIdentity(
            fsl_package_base::ObligationIdentityError::ClaimOrdinalOutOfRange { ordinal },
        )
    })?;
    Ok(ObligationIdentity::new(
        occurrence.node().clone(),
        None,
        ordinal,
    ))
}
