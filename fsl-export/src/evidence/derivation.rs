// SPDX-License-Identifier: AGPL-3.0-or-later
//! Export facts retained by the native evidence replay adapter.

use ix_trace_rs::implements;
use serde_json::Value;

/// The initial snapshot admitted during one export evidence re-derivation.
pub struct InitialSnapshot {
    /// The validated JSON document.
    pub document: Value,
    /// The admitted document identity.
    pub reference: fsl_semantics::model::observation::DocumentRef,
    /// The admitted observation bytes.
    pub snapshots: fsl_semantics::model::observation::DocumentProvision,
}

/// Native replay inputs retained from the export's existing compile pass.
pub struct ReplayDerivation {
    /// Cancellation owned by the original run.
    pub cancel: filament_exact::Cancel,
    /// The checked program and libraries.
    pub checked: fsl_replay::spine::CheckedUnit,
    /// Admitted source model packages.
    pub packages: fsl_semantics::model::intake::ModelPackageInput,
    /// Initial snapshot and its admitted observation set.
    pub initial: Option<InitialSnapshot>,
    /// Limits selected for the original run.
    pub limits: fsl_replay::spine::SpineLimits,
    /// Package identity named by the export.
    pub package_identity: String,
}

impl ReplayDerivation {
    /// Rebuild the native model runtime from the checked package and
    /// observation bytes retained by the same re-derivation pass.
    #[implements("FR-1022-AC-18")]
    pub fn model_system(&self) -> Option<fsl_eval::simulation::model::ModelSystem<'_>> {
        let initial = self.initial.as_ref()?;
        self.model_system_for(&initial.reference, &initial.snapshots)
    }

    /// Construct the same checked model system over one admitted trace state.
    /// The checked unit and selected source packages remain those retained by
    /// the original re-derivation; only its initial observation changes.
    #[implements("FR-1022-AC-18")]
    fn simulation_for<'a>(
        &'a self,
        reference: &fsl_semantics::model::observation::DocumentRef,
        snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    ) -> Option<fsl_eval::simulation::model::ModelSimulationRequest<'a>> {
        use fsl_analyze::analyze::document::DocumentSelection;
        use fsl_eval::simulation::model::{
            ExpansionLimits, ModelCheckInput, ModelSimulationRequest,
        };
        use fsl_replay::spine::DEFAULT_MODEL_MAX_CANDIDATES;

        let selected = fsl_analyze::analyze::document::SubjectSelection {
            initial_states: vec![DocumentSelection {
                authority: reference.authority.clone(),
                identity: reference.identity.clone(),
            }],
            universes: vec![DocumentSelection {
                authority: reference.authority.clone(),
                identity: reference.identity.clone(),
            }],
            ..Default::default()
        };
        let package = self.checked.package();
        let binding = selected
            .binding_with_source_packages(
                &self.packages,
                snapshots,
                package.graph().source_packages(),
            )
            .ok()?;
        Some(ModelSimulationRequest {
            input: ModelCheckInput::source(package),
            packages: binding.packages,
            normalization: self.limits.model,
            snapshots: binding.snapshots,
            initial: binding.initial,
            universes: binding.universes,
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: DEFAULT_MODEL_MAX_CANDIDATES,
            },
            meter: fsl_replay::spine::default_accounting(fsl_replay::spine::DEFAULT_WORK_UNITS),
            emit: self.limits.package.emit(),
        })
    }

    #[implements("FR-1022-AC-18", "FR-128-AC-20")]
    pub(crate) fn model_system_for<'a>(
        &'a self,
        reference: &fsl_semantics::model::observation::DocumentRef,
        snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    ) -> Option<fsl_eval::simulation::model::ModelSystem<'a>> {
        fsl_eval::simulation::model::ModelSystem::new_with_cancel(
            self.simulation_for(reference, snapshots)?,
            &self.cancel,
        )
        .ok()
    }

    #[implements("FR-1022-AC-18")]
    /// Bind and return the original initial model's native checked subject.
    pub fn checked_subject(&self) -> Option<fsl_replay::CheckedSubject<'_>> {
        let initial = self.initial.as_ref()?;
        fsl_replay::checked_subject(
            &self.simulation_for(&initial.reference, &initial.snapshots)?,
            Vec::new(),
        )
    }
}

/// An export that assembled when an evidence request re-derived it.
pub struct Assembled {
    /// The ordinary export outcome's export member.
    pub export: Value,
    /// One record per obligation, as the mapper made them.
    pub records: Vec<crate::Record>,
    /// Typed package/model inputs retained by the same pass for native replay.
    pub replay: ReplayDerivation,
}
