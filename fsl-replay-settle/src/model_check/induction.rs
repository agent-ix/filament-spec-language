// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordinary settlement of the completed source-derived induction.

use super::settle::record::{model_record_from_parts, ModelCheckRecord};
use super::settle::{row_proof, RuntimeSettlement};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::FiniteInductionObservation;
use fsl_foundation::evidence::EvidenceMode;
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::item::ModelCheckItem;
use fsl_replay_base::model_check::outcome::{BoundRuntimeOutcome, RuntimeOutcome};
use fsl_replay_base::proof_result::{Certification, ProofBasis, SettlementBasis};
use ix_trace_rs::implements;

/// Method for a completed finite induction in an ordinary result.
pub const FINITE_INDUCTION: &str = "finite-induction";

/// Settles finite induction bound to its original checked subject and claim.
pub struct FiniteInductionSettlement<'a> {
    limits: &'a ModelCheckLimits,
}

/// Original checked invariant, subject, and method result at C6 settlement.
pub struct BoundFiniteInductionOutcome<'a> {
    subject: &'a ModelSubject<'a>,
    claim: ModelCheckItem<'a>,
    outcome: RuntimeOutcome,
}

impl<'a> BoundRuntimeOutcome for BoundFiniteInductionOutcome<'a> {
    type Subject = ModelSubject<'a>;
    type Claim = ModelCheckItem<'a>;

    fn subject(&self) -> &Self::Subject {
        self.subject
    }

    fn claim(&self) -> &Self::Claim {
        &self.claim
    }

    fn outcome(&self) -> &RuntimeOutcome {
        &self.outcome
    }
}

impl<'a> FiniteInductionSettlement<'a> {
    /// Bind a completed observation to the exact checked subject and item that
    /// selected its invariant.
    #[implements("FR-951-AC-6")]
    pub fn bind(
        &self,
        subject: &'a ModelSubject<'a>,
        claim: ModelCheckItem<'a>,
        observation: FiniteInductionObservation<'a>,
    ) -> Result<BoundFiniteInductionOutcome<'a>, FiniteInductionSettlementError> {
        let ModelCheckItem::Invariant { clause } = claim else {
            return Err(FiniteInductionSettlementError::WrongClaim);
        };
        if (clause.name, clause.node, clause.claim) != observation.checked_claim() {
            return Err(FiniteInductionSettlementError::WrongClaim);
        }
        if !observation.belongs_to(subject) {
            return Err(FiniteInductionSettlementError::WrongOwner);
        }
        Ok(BoundFiniteInductionOutcome {
            subject,
            claim,
            outcome: RuntimeOutcome::FiniteInduction {
                rounds: observation.rounds(),
                final_obligations: u64::try_from(
                    observation
                        .initial_checks()
                        .checked_add(observation.preservation_checks())
                        .and_then(|checks| checks.checked_add(observation.invariant_checks()))
                        .ok_or(FiniteInductionSettlementError::CountOverflow)?,
                )
                .map_err(|_| FiniteInductionSettlementError::CountOverflow)?,
            },
        })
    }
}

impl<'a> From<&'a ModelCheckLimits> for FiniteInductionSettlement<'a> {
    fn from(limits: &'a ModelCheckLimits) -> Self {
        Self { limits }
    }
}

impl FiniteInductionSettlement<'_> {
    #[implements("FR-951-AC-6")]
    fn settle_outcome(
        &self,
        outcome: RuntimeOutcome,
        mode: EvidenceMode,
    ) -> Result<ModelCheckRecord, FiniteInductionSettlementError> {
        if mode.is_checked() {
            return Err(FiniteInductionSettlementError::RequestedVerification);
        }
        let RuntimeOutcome::FiniteInduction {
            rounds,
            final_obligations,
        } = outcome
        else {
            return Err(FiniteInductionSettlementError::WrongMethod);
        };
        let row = row_proof(
            ProofBasis::FiniteInduction {
                rounds,
                obligations: final_obligations,
            },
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
            self.limits.used(),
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

/// Inputs outside the ordinary finite induction settlement.
#[derive(Debug, thiserror::Error)]
pub enum FiniteInductionSettlementError {
    /// This settlement consumes a completed finite-induction result.
    #[error("the method did not complete finite induction")]
    WrongMethod,
    /// Only the original checked invariant may bind an induction observation.
    #[error("finite induction observation does not match its checked invariant")]
    WrongClaim,
    /// The observation was produced for a different request subject.
    #[error("finite induction observation belongs to a different model subject")]
    WrongOwner,
    /// The proof method's exact checked-obligation count did not fit its wire type.
    #[error("finite induction obligation count overflowed")]
    CountOverflow,
    /// Independently checked or persisted results use their own routes.
    #[error("ordinary finite induction does not provide requested verification evidence")]
    RequestedVerification,
}

impl<'a> RuntimeSettlement for FiniteInductionSettlement<'a> {
    type BoundOutcome = BoundFiniteInductionOutcome<'a>;
    type Record = ModelCheckRecord;
    type Error = FiniteInductionSettlementError;

    #[implements("FR-951-AC-6")]
    fn settle(
        &mut self,
        outcome: Self::BoundOutcome,
        mode: EvidenceMode,
    ) -> Result<Self::Record, Self::Error> {
        let BoundFiniteInductionOutcome { outcome, .. } = outcome;
        self.settle_outcome(outcome, mode)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::proof_result::TerminalValue;
    use ix_trace_rs::trace;

    /// Finite induction settles with its basis and no search statistics.
    #[trace("FR-951-AC-6")]
    #[test]
    fn finite_induction_keeps_its_distinct_basis_without_search_evidence() {
        let limits = ModelCheckLimits::default();
        let settlement = FiniteInductionSettlement::from(&limits);
        let proof = RuntimeOutcome::FiniteInduction {
            rounds: 3,
            final_obligations: 184,
        };
        let record = settlement
            .settle_outcome(proof, EvidenceMode::Off)
            .expect("finite induction settles as a proof");

        assert_eq!(record.method(), FINITE_INDUCTION);
        assert_eq!(record.depth(), None);
        assert_eq!(record.exploration(), None);
        assert!(!record.evidence_checked());
        assert!(record.checker.is_none());
        assert!(record.load_buffering_diagnostics().is_none());

        let TerminalValue::Proved {
            basis,
            certification: Certification::Uncertified,
        } = record.value()
        else {
            panic!("finite induction is an uncertified proof without independent evidence");
        };
        assert_eq!(
            serde_json::to_value(basis).expect("proof basis serializes"),
            serde_json::json!({ "type": "finite-induction", "rounds": 3, "obligations": 184 })
        );
    }
}
