// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-029 PL-7 (FR-289-AC-4 to FR-289-AC-6): the replayed terminal arm of a
//! process provider. The driver reads a plugin's FR-331 result with the typed
//! reader and settles a counterexample here through S6a replay; `proved` and
//! `inconclusive` results settle in `plugin_refusal`. The pre-replay
//! counterexample is the driver's wire record, not a FSL type; this module sees
//! only its replay.

use crate::settling::{refuted_record, settled_record, SettledEvidence};
use crate::TerminalRecord;
use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue};
use fsl_replay_engine::execute::ReplayRefusal;
use fsl_replay_base::result::{InputSettlement, ReplayResult};
use filament_semantic_value::catalog::Category;
use fsl_foundation::{BackendId, RequestIndex};
use ix_trace_rs::implements;

/// Independently replay one original plugin request as canonical assignments
/// (`ReplaySource::Input`). A reproduced violation settles
/// `refuted`, naming `plugin` and keeping the replay result; a replay
/// that did not reproduce it settles `inconclusive` with `replay-parity`;
/// a refusal settles through `TerminalValue`'s `From<&ReplayRefusal>`. A
/// witness-arm result is not a plugin counterexample's replay and
/// settles `failed`.
///
/// Caller-produced replay results cannot issue native standing.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::settle::plugin_counterexample_record;
/// use fsl_replay_base::result::ReplayResult;
/// use fsl_foundation::{BackendId, RequestIndex};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn supplied(result: ReplayResult) {
///     let _ = plugin_counterexample_record(RequestIndex::new(0), BackendId::new("plugin"), Ok(result));
/// }
/// ```
#[implements("FR-289-AC-4", "FR-289-AC-5", "FR-289-AC-6")]
#[implements("FR-289-AC-3")]
pub fn plugin_counterexample_record(
    request_index: RequestIndex,
    plugin: BackendId,
    job: fsl_replay_engine::execute::ReplayJob<'_, '_>,
) -> TerminalRecord {
    record_plugin_replay(request_index, plugin, fsl_replay_engine::execute::replay(job))
}

/// Fold only the result produced by this owner's replay. Raw result mapping
/// stays private, including when a client enables test support.
#[implements("FR-289-AC-3", "FR-289-AC-4", "FR-289-AC-5", "FR-289-AC-6")]
pub(crate) fn record_plugin_replay(
    request_index: RequestIndex,
    plugin: BackendId,
    replay: Result<ReplayResult, ReplayRefusal>,
) -> TerminalRecord {
    let (value, evidence) = match replay {
        Ok(ReplayResult::Input(arm))
            if arm.settlement() == InputSettlement::ReproducedWithoutWitness
                && arm.category() == Category::Violation =>
        {
            (TerminalValue::Refuted, Some(ReplayResult::Input(arm)))
        }
        Ok(ReplayResult::Input(arm)) => (
            match arm.into_disagreement() {
                Some(cause) => TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(cause)),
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
        Err(refusal) => (TerminalValue::from(&refusal), None),
    };
    if matches!(value, TerminalValue::Refuted) {
        return refuted_record(request_index, plugin, evidence);
    }
    settled_record(request_index, plugin, value, SettledEvidence::default())
}

#[cfg(test)]
mod retained_cause_tests {
    use fsl_replay_base::proof_result::vocabulary::{FslOnlyCause, PluginResultRefusal};
    use fsl_replay_base::proof_result::ProofBasis;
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
        assert_eq!(actual.certification(), fsl_replay_base::proof_result::Certification::Trusted);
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
                certification: fsl_replay_base::proof_result::Certification::Trusted,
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
        assert_eq!(certification, fsl_replay_base::proof_result::Certification::Trusted);
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod replay_result_tests;
