// SPDX-License-Identifier: AGPL-3.0-or-later
//! One semantic subject admission shared by the public entry and producer.

use super::{selected_subject, CheckedPackage, NodeKey, SubjectBinding, TransferSettlementRefusal};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::SubjectRunLimits;
use fsl_replay_base::proof_result::subject_universes::{check_universes, SubjectDocuments};
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

/// Selected subjects admitted against this checked refinement's declared models.
/// This grants no native proof custody.
///
/// ```compile_fail
/// use fsl_replay_planner::planner::AdmittedTransferSubjects;
/// use ix_trace_rs::trace;
/// #[trace("FR-1030-AC-13", "FSpec-FR-820-AC-3")]
/// fn forge(subjects: &mut AdmittedTransferSubjects<'_, '_>) { subjects.bindings = subjects.bindings; }
/// ```
pub struct AdmittedTransferSubjects<'s, 'd> {
    pub(super) package: &'s CheckedPackage,
    pub(super) refinement: NodeKey,
    pub(super) bindings: [&'s SubjectBinding<'d>; 2],
}

/// Admit initialization shape/model and every explicit universe selector once,
/// under the route's evaluation context.
///
/// # Errors
/// Retains the original semantic admission refusal and selected side/index;
/// a stop of the route is [`TransferSettlementRefusal::Stopped`].
#[implements("FR-1030-AC-13", "FSpec-FR-820-AC-3", "FR-480-AC-2")]
pub fn admit_transfer_subjects<'s, 'd>(
    package: &'s CheckedPackage,
    refinement: &NodeKey,
    bindings: [&'s SubjectBinding<'d>; 2],
    limits: SubjectRunLimits,
    exec: &mut EvalContext<'_>,
) -> Result<AdmittedTransferSubjects<'s, 'd>, TransferSettlementRefusal> {
    let (_, facts) = package
        .checker_record()
        .refinement_emitting(refinement)
        .ok_or(super::super::KeyWireError)?;
    let [concrete, abstract_subject] = bindings;
    for (side, binding, model) in [
        (
            "abstract",
            abstract_subject,
            &facts.abstract_model_selection().identity,
        ),
        (
            "concrete",
            concrete,
            &facts.concrete_model_selection().identity,
        ),
    ] {
        check_universes(
            binding.universe_selectors.iter().cloned(),
            SubjectDocuments::from_provision(binding.snapshots),
        )
        .map_err(|source| TransferSettlementRefusal::SelectedUniverse { side, source })?;
        selected_subject(package, binding)?;
        for (index, initial) in binding.initial.iter().enumerate() {
            let request = fsl_eval::simulation::model::ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(package),
                packages: binding.packages,
                snapshots: binding.snapshots,
                initial: vec![initial.clone()],
                universes: binding.universes.clone(),
                limits,
            };
            let admitted =
                fsl_eval::simulation::model::ModelSystem::over_model(request, model, exec)
                    .map(|_| ());
            admitted.map_err(|source| {
                let refused = |source| TransferSettlementRefusal::Model {
                    side,
                    index,
                    source,
                };
                match source {
                    AdmissionFailure::Stopped(stop) => match exec.route().stop_record(stop) {
                        Ok(record) => TransferSettlementRefusal::Stopped(*record),
                        Err(filament_exact::NotAStop(stop)) => {
                            refused(AdmissionFailure::Stopped(stop))
                        }
                    },
                    AdmissionFailure::Recorded(record) => {
                        TransferSettlementRefusal::Stopped(record)
                    }
                    source @ (AdmissionFailure::Refused(_)
                    | AdmissionFailure::Incomplete(_)
                    | AdmissionFailure::Fault(_)) => refused(source),
                }
            })?;
        }
    }
    Ok(AdmittedTransferSubjects {
        package,
        refinement: refinement.clone(),
        bindings,
    })
}
