// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-358: the composite equality-parity claim of a `bounded_shadow` item --
//! its claim, the falsified and verified evidence CG supplies, and the
//! reports the two entries [`crate::composite::replay_composite_parity`] and
//! [`crate::composite::settle_verified_shadow`] return.
//!
//! The claim says CG's generated shadow computes the language's composite
//! equality (FSpec FR-149) at the claimed node: the verdict under the
//! claimed operator and the occurrence-pair count. It is a claim about
//! generated code, never a property of a spec, so no result here is
//! `Refuted`.

use filament_exact::{Incomplete, ScalarLimits};

use crate::execute::ReplayRefusal;
use fsl_replay_base::proof_result::scalar_agreement::ScalarAgreement;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, ProofBasis, TerminalValue,
};
use crate::scalar::{
    CompositeEvidence, CompositeIdentity, EqualityOutcome, FalsifiedParity, NativeCause,
    NativeParityObservation, OperandRefusal, Refinement, VerifiedShadow,
};
use fsl_package_base::ObligationIdentity;

pub(crate) mod parity;

pub use parity::{replay_composite_parity, settle_verified_shadow};

/// Which limit stage left a replay incomplete. The report keeps it apart
/// from the terminal value, which is `Incomplete(ResourceExhausted)` for
/// both.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IncompleteStage {
    /// Admitting an operand reached a pre-call limit of the request: the
    /// phase, the parameter, the actual event, the counter, its configured
    /// value, the successful spend and the denied amount (FR-277). No exact
    /// evaluation ran and no charge point is named.
    Admission(Box<filament_semantic_value::supplied_stop::SuppliedStop>),
    /// FSL's exact evaluation reached a limit: FSL's counter, its configured
    /// value and the count reached.
    ExactEvaluation(Box<Incomplete>),
    /// The refinement run reached a ceiling before it finished (CG
    /// FR-028-AC-24).
    RefinementCeiling,
}

/// What a falsified-item replay found, one per row F-1 to F-7. None of these
/// is a `Refuted` result.
#[derive(Debug)]
pub enum CompositeParityResult {
    /// Row F-1: the refinement run found the shadow and the production code
    /// disagree. `Failed`, whatever the operands' admission, the native
    /// observation or the comparison would give.
    Disagreed,
    /// Row F-3: an operand failed admission; nothing was evaluated.
    RefusedInput(OperandRefusal),
    /// Row F-2: the native run stopped before it produced an outcome to
    /// compare. `Failed`, a generated-artifact fault, settled before any
    /// admission or exact evaluation.
    GeneratedFault {
        /// The native observation, with the driver's cause.
        native: NativeParityObservation,
    },
    /// Rows F-4, F-5 and F-6: a limit stopped the settlement, at this stage.
    Incomplete {
        /// The stage that stopped.
        stage: IncompleteStage,
    },
    /// Row F-7: the exact outcome and the retained shadow outcome differ in
    /// the verdict or the pair count: a CG defect, `Failed`.
    Diverged {
        /// FSL's exact outcome.
        exact: EqualityOutcome,
        /// The retained shadow outcome.
        shadow: EqualityOutcome,
        /// The accounting charges the evaluation incurred.
        charges: ScalarLimits,
    },
    /// Row F-7: the exact outcome equals the shadow's: the counterexample
    /// does not reproduce, `Inconclusive(ScalarAgrees)`.
    Agrees {
        /// The claim and the outcome both sides reached.
        agreement: ScalarAgreement,
        /// The accounting charges the evaluation incurred.
        charges: ScalarLimits,
    },
    /// A common step refused: the request is not this claim.
    Refused(Box<ReplayRefusal>),
}

impl CompositeParityResult {
    /// The terminal value this result settles for the proof envelope.
    pub fn terminal_value(&self) -> TerminalValue {
        match self {
            Self::Disagreed | Self::GeneratedFault { .. } | Self::Diverged { .. } => {
                TerminalValue::Failed
            }
            Self::RefusedInput(refusal) => {
                TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(refusal.code()))
            }
            Self::Incomplete { .. } => {
                TerminalValue::Incomplete(IncompleteCause::ResourceExhausted)
            }
            Self::Agrees { agreement, .. } => {
                TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(agreement.clone()))
            }
            Self::Refused(refusal) => TerminalValue::from(&**refusal),
        }
    }
}

/// What a falsified-item replay settled, with the claim identity carried
/// unchanged on every outcome, a refusal included.
#[derive(Debug)]
pub struct CompositeParityReport {
    claim: CompositeIdentity,
    result: CompositeParityResult,
}

impl CompositeParityReport {
    pub(crate) fn new(claim: CompositeIdentity, result: CompositeParityResult) -> Self {
        Self { claim, result }
    }

    /// The full claim: the identity members and the observation, on every
    /// outcome. A consumer checks `claim()` equals the claim it sent.
    pub fn claim(&self) -> &CompositeIdentity {
        &self.claim
    }

    /// The obligation identity the request carried.
    pub fn obligation(&self) -> ObligationIdentity {
        self.claim.obligation.clone()
    }

    /// What the replay found.
    pub fn result(&self) -> &CompositeParityResult {
        &self.result
    }

    /// The terminal value this report settles.
    pub fn terminal_value(&self) -> TerminalValue {
        self.result.terminal_value()
    }
}

/// What a verified-item settlement found, one per row V-1 to V-5, or a
/// refusal. None of these is a `Refuted` result.
#[derive(Debug)]
pub enum VerifiedShadowResult {
    /// Row V-1: the refinement run found the shadow and the production code
    /// disagree: `Failed`.
    Disagreed,
    /// Row V-2: the refinement run reached a ceiling:
    /// `Incomplete(ResourceExhausted)`, with the stage recorded.
    Incomplete {
        /// Always [`IncompleteStage::RefinementCeiling`].
        stage: IncompleteStage,
    },
    /// Row V-3: a proof with no SUCCESS check: vacuous.
    Vacuous,
    /// Row V-4: the refinement run was exhaustive and every derived position
    /// is covered: a proof.
    Proved {
        /// The SUCCESS count of the verified run.
        success_checks: u32,
    },
    /// Row V-5: evidence for the bounds the harness ran, never promoted to a
    /// proof.
    Tested,
    /// A common step refused: the request is not this claim.
    Refused(Box<ReplayRefusal>),
}

impl VerifiedShadowResult {
    /// The terminal value this result settles for the proof envelope.
    pub fn terminal_value(&self) -> TerminalValue {
        match self {
            Self::Disagreed => TerminalValue::Failed,
            Self::Incomplete { .. } => {
                TerminalValue::Incomplete(IncompleteCause::ResourceExhausted)
            }
            Self::Vacuous => TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 0 },
                certification: Certification::Certified,
            },
            Self::Proved { success_checks } => TerminalValue::Proved {
                basis: ProofBasis::Checks {
                    success_checks: *success_checks,
                },
                certification: Certification::Certified,
            },
            Self::Tested => TerminalValue::Tested,
            Self::Refused(refusal) => TerminalValue::from(&**refusal),
        }
    }
}

/// What a verified-item settlement settled, with the claim identity carried
/// unchanged on every outcome, a refusal included.
#[derive(Debug)]
pub struct VerifiedShadowReport {
    claim: CompositeIdentity,
    result: VerifiedShadowResult,
}

impl VerifiedShadowReport {
    pub(crate) fn new(claim: CompositeIdentity, result: VerifiedShadowResult) -> Self {
        Self { claim, result }
    }

    /// The full claim: the identity members and the observation, on every
    /// outcome. A consumer checks `claim()` equals the claim it sent.
    pub fn claim(&self) -> &CompositeIdentity {
        &self.claim
    }

    /// The obligation identity the request carried.
    pub fn obligation(&self) -> ObligationIdentity {
        self.claim.obligation.clone()
    }

    /// What the settlement found.
    pub fn result(&self) -> &VerifiedShadowResult {
        &self.result
    }

    /// The terminal value this report settles.
    pub fn terminal_value(&self) -> TerminalValue {
        self.result.terminal_value()
    }
}
