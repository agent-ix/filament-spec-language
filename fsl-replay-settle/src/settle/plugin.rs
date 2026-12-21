// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-029 PL-7 (FR-289-AC-4 to FR-289-AC-6): the replayed terminal arm of a
//! process provider. The driver reads a plugin's FR-331 result with the typed
//! reader and settles a counterexample here through S6a replay; `proved` and
//! `inconclusive` results settle in `plugin_refusal`. The pre-replay
//! counterexample is the driver's wire record, not a FSL type; this module sees
//! only its replay.

use crate::settling::{refuted_record, settled_record, SettledEvidence};
use crate::TerminalRecord;
use filament_semantic_value::catalog::Category;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue};
use fsl_replay_base::result::{InputSettlement, ReplayResult};
use fsl_replay_engine::execute::ReplayRefusal;
use ix_trace_rs::implements;

/// Independently replay one original plugin request as canonical assignments
/// (`ReplaySource::Input`). A reproduced violation settles
/// `refuted`, naming `plugin` and keeping the replay result; a replay
/// that did not reproduce it settles `inconclusive` with `replay-parity`;
/// an ordinary refusal settles through `TerminalValue`'s
/// `From<&ReplayRefusal>`. A stop-bearing refusal is returned unchanged in
/// `Err`, so its original stop remains available to the caller. A witness-arm
/// result is not a plugin counterexample's replay and settles `failed`.
///
/// Caller-produced replay results cannot issue native standing.
///
/// # Errors
/// Returns the original refusal unchanged when replay stopped or when a
/// refusal carries a typed stop.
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
) -> Result<TerminalRecord, ReplayRefusal> {
    record_plugin_replay(
        request_index,
        plugin,
        fsl_replay_engine::execute::replay(job),
    )
}

/// Fold only the result produced by this owner's replay. Raw result mapping
/// stays private, including when a client enables test support.
#[implements("FR-289-AC-3", "FR-289-AC-4", "FR-289-AC-5", "FR-289-AC-6")]
pub(crate) fn record_plugin_replay(
    request_index: RequestIndex,
    plugin: BackendId,
    replay: Result<ReplayResult, ReplayRefusal>,
) -> Result<TerminalRecord, ReplayRefusal> {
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
        Err(refusal) if stop_bearing(&refusal) => return Err(refusal),
        Err(refusal) => (TerminalValue::from(&refusal), None),
    };
    if matches!(value, TerminalValue::Refuted) {
        return Ok(refuted_record(request_index, plugin, evidence));
    }
    Ok(settled_record(
        request_index,
        plugin,
        value,
        SettledEvidence::default(),
    ))
}

fn stop_bearing(refusal: &ReplayRefusal) -> bool {
    use fsl_replay_engine::execute::ReplayRefusal as R;
    match refusal {
        R::Stopped(_)
        | R::ValueMaterialization(_)
        | R::CertificateRetention { .. }
        | R::Admission(fsl_semantics::model::observation::AdmissionFailure::Stopped(_))
        | R::RuntimeValuePathComparison(
            fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure::Stopped(_),
        ) => true,
        R::NativeExpansion(stop) => stop.kernel.is_some() || stop.limit.is_some(),
        R::NativeProtocolKey(original) => matches!(
            original.as_ref(),
            fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal::Stopped { .. }
                | fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal::RecordedStop(_)
                | fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::Stopped(_)
                )
        ),
        R::NativeClause(original) => matches!(
            original.as_ref(),
            fsl_eval::simulation::model::PendingClauseForm::Read(
                fsl_package_read::BareClauseRefusal::Stopped(_)
            ) | fsl_eval::simulation::model::PendingClauseForm::Read(
                fsl_package_read::BareClauseRefusal::Selection(
                    fsl_package_read::BareSelectionFailure::Slot(
                        fsl_package_read::SlotSelectionFailure::Stopped(_)
                    )
                )
            ) | fsl_eval::simulation::model::PendingClauseForm::Build(
                fsl_semantics::source::PackageClauseRefusal::Stopped(_)
            ) | fsl_eval::simulation::model::PendingClauseForm::Build(
                fsl_semantics::source::PackageClauseRefusal::Domains(
                    fsl_semantics::family::ClassifyFailure::Stopped(_)
                )
            )
        ),
        R::NativeClausePreparation(original) => matches!(
            original.as_ref(),
            fsl_eval::simulation::model::PendingPackageForm::Preparation(preparation)
                if matches!(
                    preparation.as_ref(),
                    fsl_package_read::input_preparation::InputPreparationFailure::Stop(_)
                        | fsl_package_read::input_preparation::InputPreparationFailure::Graph(
                            fsl_package_base::wire_id::NativeWireGraphError::Funding(_)
                        )
                        | fsl_package_read::input_preparation::InputPreparationFailure::Codec(
                            fsl_package_base::wire_id::WireGraphPreparationError::Stopped(_)
                        )
                        | fsl_package_read::input_preparation::InputPreparationFailure::Graph(
                            fsl_package_base::wire_id::NativeWireGraphError::Preparation(
                                fsl_package_base::wire_id::WireGraphPreparationError::Stopped(_)
                            )
                        )
                )
        ) || matches!(
            original.as_ref(),
            fsl_eval::simulation::model::PendingPackageForm::Model(
                fsl_semantics::model::observation::AdmissionFailure::Stopped(_)
            ) | fsl_eval::simulation::model::PendingPackageForm::SourceModel(
                fsl_package_read::source_model_read::SourceModelFault::Stopped(_)
            ) | fsl_eval::simulation::model::PendingPackageForm::World(
                fsl_package_read::BareSelectionFailure::Slot(
                    fsl_package_read::SlotSelectionFailure::Stopped(_)
                )
            ) | fsl_eval::simulation::model::PendingPackageForm::ProbabilisticNodes(
                fsl_package_read::probabilistic_read::ProbabilisticReadFault::Stopped(_)
            ) | fsl_eval::simulation::model::PendingPackageForm::Probabilistic(
                fsl_semantics::source::PackageProbabilisticRefusal::Stopped(_)
            )
        ) || matches!(
            original.as_ref(),
            fsl_eval::simulation::model::PendingPackageForm::Task(task)
                if matches!(
                    task.as_ref(),
                    fsl_package_read::TaskInputRefusal::Preparation(_)
                        | fsl_package_read::TaskInputRefusal::Graph(
                            fsl_package_base::wire_id::NativeWireGraphError::Funding(_)
                        )
                        | fsl_package_read::TaskInputRefusal::Codec(
                            fsl_package_base::wire_id::WireGraphPreparationError::Stopped(_)
                        )
                        | fsl_package_read::TaskInputRefusal::Graph(
                            fsl_package_base::wire_id::NativeWireGraphError::Preparation(
                                fsl_package_base::wire_id::WireGraphPreparationError::Stopped(_)
                            )
                        )
                )
        ),
        R::InitialMapping(original) => matches!(
            &original.cause,
            fsl_replay_base::proof_result::refinement_values::EvalFailure::Evaluation(outcome)
                if matches!(
                    outcome.as_ref(),
                    fsl_eval::simulation::model::ClauseOutcome::KernelStopped(_)
                )
        ),
        R::ObservedTemporalRefusal(fsl_eval::temporal::TemporalRefusal::NativeConstruction(
            outcome,
        )) => matches!(
            outcome.as_ref(),
            fsl_eval::simulation::model::ClauseOutcome::KernelStopped(_)
        ),
        _ => false,
    }
}

#[cfg(test)]
mod retained_cause_tests {
    use super::*;
    use fsl_replay_base::proof_result::vocabulary::{FslOnlyCause, PluginResultRefusal};
    use fsl_replay_base::proof_result::ProofBasis;
    use ix_trace_rs::trace;

    #[trace("FR-1052-AC-4", "FSpec-FR-331-AC-87")]
    #[test]
    fn plugin_refuses_the_policy_cause_and_returns_its_original_proof() {
        let proof = TerminalRecord::from_plugin_proof(
            RequestIndex::new(0),
            BackendId::new("plugin"),
            ProofBasis::BoundedComplete { depth: 3 },
        )
        .unwrap();
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Retained, 65_536);
        let policy = Box::new(proof)
            .require_certified(fsl_replay_base::test_support::fixture_bounds(), &storage)
            .unwrap();
        let TerminalValue::Inconclusive(cause) = (*policy).into_value() else {
            panic!("the core must withhold the uncertified plugin proof");
        };
        let InconclusiveCause::RetainedProofNotCertified(original) = &cause else {
            panic!("the policy must retain the original native proof");
        };
        let original_basis = std::ptr::from_ref(original.basis());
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
        assert_eq!(
            actual.certification(),
            fsl_replay_base::proof_result::Certification::Trusted
        );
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
        assert_eq!(
            certification,
            fsl_replay_base::proof_result::Certification::Trusted
        );
    }

    #[trace("FR-289-AC-3", "FR-289-AC-6")]
    #[test]
    fn plugin_replay_returns_the_original_portable_stop() {
        let original = Box::new(fsl_foundation::stop_record::StopRecord {
            cause: fsl_foundation::stop_record::StopCause::Cancelled,
            setting: None,
            bound: None,
            needed: None,
            location: None,
            call_stack: Vec::new(),
            position: None,
            steps: None,
        });
        let original_ptr = std::ptr::from_ref(original.as_ref());
        let result = record_plugin_replay(
            RequestIndex::new(0),
            BackendId::new("plugin"),
            Err(ReplayRefusal::Stopped(original)),
        );
        let Err(ReplayRefusal::Stopped(returned)) = result else {
            panic!("plugin replay must return the original stopped refusal");
        };
        assert!(std::ptr::eq(returned.as_ref(), original_ptr));
    }

    #[trace("FR-289-AC-3", "FR-289-AC-6")]
    #[test]
    fn plugin_replay_returns_the_original_nonportable_stop() {
        let original = filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: 73,
        });
        let result = record_plugin_replay(
            RequestIndex::new(0),
            BackendId::new("plugin"),
            Err(ReplayRefusal::ValueMaterialization(original.clone())),
        );
        assert!(matches!(
            result,
            Err(ReplayRefusal::ValueMaterialization(stop)) if stop == original
        ));
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod replay_result_tests;
