// SPDX-License-Identifier: AGPL-3.0-or-later
//! One semantic subject admission shared by the public entry and producer.

use super::{selected_subject, CheckedPackage, NodeKey, SubjectBinding, TransferSettlementRefusal};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::SubjectRunLimits;
use fsl_replay_base::proof_result::subject_universes::{
    check_universes_bounded, BoundedUniverseSelectionError, SubjectDocuments,
};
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
    pub(super) bounds: filament_exact::Bounds,
}

impl AdmittedTransferSubjects<'_, '_> {
    pub(super) fn poll(&self) -> Result<(), TransferSettlementRefusal> {
        self.bounds
            .poll()
            .map_err(TransferSettlementRefusal::Stopped)
    }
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
    exec.bounds()
        .poll()
        .map_err(TransferSettlementRefusal::Stopped)?;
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
        exec.bounds()
            .poll()
            .map_err(TransferSettlementRefusal::Stopped)?;
        check_universes_bounded(
            binding.universe_selectors.iter().cloned(),
            SubjectDocuments::from_provision(binding.snapshots),
            exec.bounds(),
        )
        .map_err(|error| match error {
            BoundedUniverseSelectionError::Stopped(stop) => {
                TransferSettlementRefusal::Stopped(stop)
            }
            BoundedUniverseSelectionError::Refused(source) => {
                TransferSettlementRefusal::SelectedUniverse { side, source }
            }
        })?;
        selected_subject(package, binding, exec.bounds())?;
        for (index, initial) in binding.initial.iter().enumerate() {
            exec.bounds()
                .poll()
                .map_err(TransferSettlementRefusal::Stopped)?;
            let request = fsl_eval::simulation::model::ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(package),
                packages: binding.packages,
                snapshots: binding.snapshots,
                initial: vec![initial.clone()],
                universes: binding.universes.clone(),
                limits,
            };
            fsl_eval::simulation::model::ModelSystem::over_model(request, model, exec).map_err(
                |source| match source {
                    AdmissionFailure::Stopped(stop) => TransferSettlementRefusal::Stopped(stop),
                    source => TransferSettlementRefusal::Model {
                        side,
                        index,
                        source,
                    },
                },
            )?;
        }
    }
    Ok(AdmittedTransferSubjects {
        package,
        refinement: refinement.clone(),
        bindings,
        bounds: exec.bounds().clone(),
    })
}
