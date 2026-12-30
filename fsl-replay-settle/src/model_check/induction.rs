// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordinary settlement of the completed source-derived induction.

use super::settle::record::{model_record_from_parts, ModelCheckRecord};
use super::settle::{row_proof, RuntimeSettlement};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::outcome::{RuntimeOutcome, VerificationOptions};
use fsl_replay_base::proof_result::{Certification, ProofBasis, SettlementBasis};
use ix_trace_rs::implements;

/// Method for a completed finite induction in an ordinary result.
pub const FINITE_INDUCTION: &str = "finite-induction";

/// Binds the caller's model limits to the ordinary finite induction result.
pub struct FiniteInductionSettlement<'a>(pub &'a ModelCheckLimits);

/// Inputs outside the ordinary finite induction settlement.
#[derive(Debug, thiserror::Error)]
pub enum FiniteInductionSettlementError {
    /// This settlement consumes a completed proof.
    #[error("the method did not complete finite induction")]
    WrongMethod,
    /// Independently checked or persisted results use their own routes.
    #[error("ordinary finite induction does not provide requested verification evidence")]
    RequestedVerification,
}

impl RuntimeSettlement for FiniteInductionSettlement<'_> {
    type Record = ModelCheckRecord;
    type Error = FiniteInductionSettlementError;

    #[implements("FR-951-AC-6")]
    fn settle(
        &mut self,
        outcome: RuntimeOutcome,
        options: VerificationOptions,
    ) -> Result<Self::Record, Self::Error> {
        if options.independent_check || options.write_evidence {
            return Err(FiniteInductionSettlementError::RequestedVerification);
        }
        let RuntimeOutcome::FiniteInduction { depth } = outcome else {
            return Err(FiniteInductionSettlementError::WrongMethod);
        };
        let row = row_proof(
            ProofBasis::finite_induction(depth),
            Certification::Uncertified,
            SettlementBasis::ClosedScope,
        );
        Ok(model_record_from_parts(
            None,
            row.canonical_refusal,
            row.value,
            row.label,
            row.basis,
            row.execution,
            row.truth,
            FINITE_INDUCTION.to_owned(),
            None,
            self.0.used(),
            None,
            Vec::new(),
            Vec::new().into(),
            None,
            None,
            None,
            None,
            None,
            None,
            None,
        ))
    }
}
