// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-029 PL-7 (FR-289-AC-4 to FR-289-AC-6): the terminal arms of a process
//! provider. The driver reads a plugin's FR-331 result with the typed reader
//! and settles it here: a counterexample through S6a replay, a `proved` as a
//! `trusted` proof, and a result that claims an FSL-only cause as a tool
//! failure. The pre-replay counterexample is the driver's wire record, not a
//! FSL type; this module sees only its replay.

use super::plugin_refusal::{
    FslOnlyCause, PluginInconclusiveRefused, PluginResultRefusal, ValueFault,
    PLUGIN_WIRE_KANI_VACUOUS_PROOF,
};
use super::{
    Certification, InconclusiveCause, ProofBasis, TerminalRecord, TerminalValue,
    PREMISE_UNPROVED_KIND, PROOF_NOT_CERTIFIED_KIND, PROVIDER_ANSWER_UNCONFIRMED_KIND,
    REPLAY_PARITY_KIND, REPLAY_REFUSED_KIND, TRANSFER_NOT_PRESERVING_KIND,
};
use crate::execute::ReplayRefusal;
use crate::hybrid::{ClaimHorizon, SolverCoverage};
use crate::result::{InputSettlement, ReplayResult};
use filament_semantic_value::catalog::Category;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_semantics::check::CheckedHybridClaim;
use ix_trace_rs::implements;

/// Read the cause kind a plugin's `inconclusive` result names: an FSL-only
/// kind is refused, any other kind is the caller's to read.
#[ix_trace_rs::string_edge]
pub fn read_plugin_cause_kind(kind: &str) -> Result<(), PluginResultRefusal> {
    let claimed = match kind {
        REPLAY_PARITY_KIND => FslOnlyCause::ReplayParity,
        REPLAY_REFUSED_KIND => FslOnlyCause::ReplayRefused,
        PLUGIN_WIRE_KANI_VACUOUS_PROOF => FslOnlyCause::KaniVacuousProof,
        PREMISE_UNPROVED_KIND => FslOnlyCause::PremiseUnproved,
        TRANSFER_NOT_PRESERVING_KIND => FslOnlyCause::TransferNotPreserving,
        PROVIDER_ANSWER_UNCONFIRMED_KIND => FslOnlyCause::ProviderAnswerUnconfirmed,
        PROOF_NOT_CERTIFIED_KIND => FslOnlyCause::ProofNotCertified,
        _ => return Ok(()),
    };
    Err(PluginResultRefusal::FslOnlyCause(claimed))
}

impl TerminalRecord {
    /// A plugin counterexample settled by its S6a replay as canonical
    /// assignments (`ReplaySource::Input`). A reproduced violation settles
    /// `refuted`, naming `plugin` and keeping the replay result; a replay
    /// that did not reproduce it settles `inconclusive` with `replay-parity`;
    /// a refusal settles through [`TerminalValue::from_replay_refusal`]. A
    /// witness-arm result is not a plugin counterexample's replay and
    /// settles `failed`.
    #[implements("FR-289-AC-4", "FR-289-AC-5", "FR-289-AC-6")]
    pub fn from_plugin_counterexample(
        request_index: RequestIndex,
        plugin: BackendId,
        replay: Result<ReplayResult, ReplayRefusal>,
    ) -> Self {
        let (value, evidence) = match replay {
            Ok(ReplayResult::Input(arm))
                if arm.settlement() == InputSettlement::ReproducedWithoutWitness
                    && arm.category() == Category::Violation =>
            {
                (TerminalValue::Refuted, Some(ReplayResult::Input(arm)))
            }
            Ok(ReplayResult::Input(arm)) => (
                match arm.into_disagreement() {
                    Some(cause) => {
                        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(cause))
                    }
                    // Reproduced, yet not a violation: nothing was refuted.
                    None => TerminalValue::Failed,
                },
                None,
            ),
            Ok(ReplayResult::Witness(_)) => (TerminalValue::Failed, None),
            Ok(ReplayResult::ObservedTemporal(_)) => (TerminalValue::Failed, None),
            Ok(ReplayResult::ModelGraph(_)) => (TerminalValue::Failed, None),
            Ok(ReplayResult::ProtocolAnalysis(_)) => (TerminalValue::Failed, None),
            Ok(ReplayResult::Hybrid(_)) => (TerminalValue::Failed, None),
            Err(refusal) => (TerminalValue::from_replay_refusal(&refusal), None),
        };
        let mut record = Self::with_backend(request_index, plugin, value);
        record.replay = evidence;
        record
    }

    /// A plugin's `proved` result: `proved` with the basis the plugin
    /// reports, the certification `trusted` and `plugin`'s identity
    /// (ADR-029 PL-7, RU-4). The Kani check-count basis is refused, and so
    /// is a `bounded-solver` basis, which only a hybrid claim's coverage can
    /// admit ([`TerminalRecord::from_hybrid_plugin_proof`], FR-250): it is
    /// `Malformed` at `/basis/type`.
    pub fn from_plugin_proof(
        request_index: RequestIndex,
        plugin: BackendId,
        basis: ProofBasis,
    ) -> Result<Self, PluginResultRefusal> {
        if matches!(basis, ProofBasis::BoundedSolver { .. }) {
            return Err(PluginResultRefusal::Malformed {
                pointer: "/basis/type".to_owned(),
                cause: ValueFault::InvalidValue,
            });
        }
        Self::trusted_proof(request_index, plugin, basis)
    }

    fn trusted_proof(
        request_index: RequestIndex,
        plugin: BackendId,
        basis: ProofBasis,
    ) -> Result<Self, PluginResultRefusal> {
        // Exhaustive on purpose: a new `ProofBasis` variant must be decided
        // here. A basis whose certificate or evidence the core checks
        // (ADR-018 §1, ADR-026, ADR-028) is never a plugin's to claim.
        match basis {
            ProofBasis::Checks { .. }
            | ProofBasis::ClosedForm { .. }
            | ProofBasis::ExactValue { .. }
            | ProofBasis::ValueBounds { .. }
            | ProofBasis::ZoneCertified
            | ProofBasis::Witness { .. } => {
                return Err(PluginResultRefusal::CoreOnlyBasis);
            }
            ProofBasis::Exhaustive
            | ProofBasis::BoundedComplete { .. }
            | ProofBasis::Inductive { .. }
            | ProofBasis::BoundedSolver { .. }
            | ProofBasis::InductiveSolver { .. }
            | ProofBasis::Reduced { .. } => {}
        }
        Ok(Self::with_backend(
            request_index,
            plugin,
            TerminalValue::Proved {
                basis,
                certification: Certification::Trusted,
            },
        ))
    }

    /// A trusted plugin proof over a hybrid claim. A bounded solver basis
    /// settles `proved` only if it covers every state the claim reads;
    /// otherwise its bounds settle `insufficient-horizon` (FR-250-AC-7).
    /// Other admitted plugin bases retain their FR-290 settlement.
    pub fn from_hybrid_plugin_proof(
        request_index: RequestIndex,
        plugin: BackendId,
        basis: ProofBasis,
        claim: &CheckedHybridClaim,
    ) -> Result<Self, PluginResultRefusal> {
        let claim = ClaimHorizon::of(claim);
        if let ProofBasis::BoundedSolver {
            horizon,
            jumps,
            exhaustive,
            ..
        } = &basis
        {
            let coverage = SolverCoverage::Bounded {
                horizon: horizon.clone(),
                jumps: *jumps,
                exhaustive: exhaustive.clone(),
            };
            if !crate::hybrid::covers(&coverage, &claim) {
                // The core derives this cause from coverage; the plugin did not claim it.
                return Ok(Self::with_backend(
                    request_index,
                    plugin,
                    TerminalValue::Inconclusive(InconclusiveCause::InsufficientHorizon {
                        horizon: horizon.clone(),
                        jumps: *jumps,
                        exhaustive: exhaustive.clone(),
                    }),
                ));
            }
        }
        Self::trusted_proof(request_index, plugin, basis)
    }

    /// A plugin's `inconclusive` result with the typed cause the driver read
    /// from the wire. `replay-parity` and `replay-refused` are FSL's own and
    /// are refused (the cause `kani_vacuous_proof` has no
    /// [`InconclusiveCause`] value; [`read_plugin_cause_kind`] refuses its
    /// spelling).
    /// A refusal retains the complete original typed cause.
    #[implements("FR-289-AC-12", "FR-1052-AC-4", "FSpec-FR-331-AC-87")]
    #[allow(
        clippy::result_large_err,
        reason = "Return the original native cause without another allocation"
    )]
    pub fn from_plugin_inconclusive(
        request_index: RequestIndex,
        plugin: BackendId,
        cause: InconclusiveCause,
    ) -> Result<Self, PluginInconclusiveRefused> {
        let refused = match &cause {
            InconclusiveCause::ReplayParity(_)
            | InconclusiveCause::RetainedRefinementReplayParity(_) => {
                Some(FslOnlyCause::ReplayParity)
            }
            InconclusiveCause::ReplayRefused(_)
            | InconclusiveCause::ReplayRefusedAtBound { .. }
            | InconclusiveCause::ReplayRefusedAtLimit { .. } => Some(FslOnlyCause::ReplayRefused),
            InconclusiveCause::PremiseUnproved { .. } => Some(FslOnlyCause::PremiseUnproved),
            InconclusiveCause::TransferNotPreserving { .. } => {
                Some(FslOnlyCause::TransferNotPreserving)
            }
            InconclusiveCause::ProviderAnswerUnconfirmed { .. } => {
                Some(FslOnlyCause::ProviderAnswerUnconfirmed)
            }
            InconclusiveCause::ProofNotCertified { .. }
            | InconclusiveCause::RetainedProofNotCertified(_) => {
                Some(FslOnlyCause::ProofNotCertified)
            }
            _ => None,
        };
        match refused {
            Some(kind) => Err(PluginInconclusiveRefused {
                refusal: PluginResultRefusal::FslOnlyCause(kind),
                original: cause,
            }),
            None => Ok(Self::with_backend(
                request_index,
                plugin,
                TerminalValue::Inconclusive(cause),
            )),
        }
    }
}

#[cfg(test)]
mod retained_cause_tests {
    use super::*;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use ix_trace_rs::trace;

    #[trace("FR-1052-AC-4", "FSpec-FR-331-AC-87")]
    #[test]
    fn plugin_refuses_the_policy_cause_and_returns_its_original_proof() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 64,
            output_bytes: 65_536,
        });
        owner.admit_work(3).unwrap();
        let proof = TerminalRecord::from_plugin_proof(
            RequestIndex::new(0),
            BackendId::new("plugin"),
            ProofBasis::BoundedComplete { depth: 3 },
        )
        .unwrap();
        let policy = Box::new(proof).require_certified(&mut owner).unwrap();
        let TerminalValue::Inconclusive(cause) = (*policy).into_value() else {
            panic!("the core must withhold the uncertified plugin proof");
        };
        let InconclusiveCause::RetainedProofNotCertified(original) = &cause else {
            panic!("the policy must retain the original native proof");
        };
        let original_basis = std::ptr::from_ref(original.basis());
        let prefix = (owner.work_units(), owner.output_bytes());
        let refused = TerminalRecord::from_plugin_inconclusive(
            RequestIndex::new(0),
            BackendId::new("plugin"),
            cause,
        )
        .expect_err("a plugin cannot launder the core's policy refusal");
        assert_eq!(
            refused.refusal,
            PluginResultRefusal::FslOnlyCause(FslOnlyCause::ProofNotCertified)
        );
        let InconclusiveCause::RetainedProofNotCertified(actual) = refused.original else {
            panic!("the exact original retained proof must be returned on refusal");
        };
        assert!(std::ptr::eq(actual.basis(), original_basis));
        assert!(matches!(
            actual.basis(),
            ProofBasis::BoundedComplete { depth: 3 }
        ));
        assert_eq!(actual.certification(), super::super::Certification::Trusted);
        assert_eq!((owner.work_units(), owner.output_bytes()), prefix);
    }

    #[trace("FR-1052-AC-4", "FSpec-FR-331-AC-87")]
    #[test]
    fn plugin_refuses_the_owned_policy_cause_without_copying_its_basis() {
        let basis = Box::new(ProofBasis::BoundedComplete { depth: 4 });
        let original = std::ptr::from_ref(basis.as_ref());
        let refused = TerminalRecord::from_plugin_inconclusive(
            RequestIndex::new(0),
            BackendId::new("plugin"),
            InconclusiveCause::ProofNotCertified {
                basis: Some(basis),
                certification: super::super::Certification::Trusted,
            },
        )
        .unwrap_err();
        assert_eq!(
            refused.refusal,
            PluginResultRefusal::FslOnlyCause(FslOnlyCause::ProofNotCertified)
        );
        let InconclusiveCause::ProofNotCertified {
            basis: Some(basis),
            certification,
        } = refused.original
        else {
            panic!("the owned native cause must be returned on refusal");
        };
        assert!(std::ptr::eq(basis.as_ref(), original));
        assert_eq!(certification, super::super::Certification::Trusted);
    }
}
