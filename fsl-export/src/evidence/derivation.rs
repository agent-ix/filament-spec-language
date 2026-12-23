// SPDX-License-Identifier: AGPL-3.0-or-later
//! Export facts retained by the native evidence replay adapter.

use ix_trace_rs::implements;
use serde_json::Value;

/// The initial snapshot admitted during one export evidence re-derivation.
pub struct InitialSnapshot {
    /// The validated JSON document.
    pub(crate) document: Value,
    /// The admitted document identity.
    pub(crate) reference: fsl_semantics::model::observation::DocumentRef,
    /// The admitted observation bytes.
    pub(crate) snapshots: fsl_semantics::model::observation::DocumentProvision,
}

impl InitialSnapshot {
    /// Construct an admitted initial snapshot for a replay derivation.
    pub fn new(
        document: Value,
        reference: fsl_semantics::model::observation::DocumentRef,
        snapshots: fsl_semantics::model::observation::DocumentProvision,
    ) -> Self {
        Self {
            document,
            reference,
            snapshots,
        }
    }

    /// The admitted snapshot document supplied to the export mapper.
    pub fn document(&self) -> &Value {
        &self.document
    }
}

/// Native replay inputs retained from the export's existing compile pass.
pub struct ReplayDerivation {
    /// Cancellation owned by the original run.
    pub(crate) cancel: filament_exact::Cancel,
    /// The value limits every value of the replay fits.
    pub(crate) accounting: filament_exact::ValueLimits,
    /// The checked program and libraries.
    pub(crate) checked: fsl_replay::spine::CheckedUnit,
    /// Admitted source model packages.
    pub(crate) packages: fsl_semantics::model::intake::ModelPackageInput,
    /// Initial snapshot and its admitted observation set.
    pub(crate) initial: Option<InitialSnapshot>,
    /// Limits selected for the original run.
    pub(crate) limits: fsl_replay::spine::SpineLimits,
    /// Package identity named by the export.
    pub(crate) package_identity: String,
}

impl ReplayDerivation {
    /// Retain the checked inputs from the command's original compile pass.
    pub fn new(
        cancel: filament_exact::Cancel,
        accounting: filament_exact::ValueLimits,
        checked: fsl_replay::spine::CheckedUnit,
        packages: fsl_semantics::model::intake::ModelPackageInput,
        initial: Option<InitialSnapshot>,
        limits: fsl_replay::spine::SpineLimits,
        package_identity: String,
    ) -> Self {
        Self {
            cancel,
            accounting,
            checked,
            packages,
            initial,
            limits,
            package_identity,
        }
    }

    /// Consume this derivation without its original initial observation.
    #[cfg(feature = "test-support")]
    pub(crate) fn without_initial(mut self) -> Self {
        self.initial = None;
        self
    }

    /// The bounds of the replay route: the original run's value limits over
    /// its cancellation handle.
    pub(crate) fn bounds(&self) -> filament_exact::Bounds {
        fsl_replay_spine::route::route_bounds(self.accounting, &self.cancel)
    }

    /// Rebuild the native model runtime from the checked package and
    /// observation bytes retained by the same re-derivation pass.
    ///
    /// # Errors
    ///
    /// The stop of the route: its bounds, storage or cancellation ended the
    /// admission. `None` when the export retains no initial observation or
    /// the admission refuses it.
    #[implements("FR-1022-AC-18")]
    pub fn model_system(
        &self,
        ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<
        Option<fsl_eval::simulation::model::ModelSystem<'_>>,
        fsl_eval::simulation::ExpansionFailure,
    > {
        let Some(initial) = self.initial.as_ref() else {
            return Ok(None);
        };
        self.model_system_for(&initial.reference, &initial.snapshots, ctx)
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
                package.checker_record().source_packages(),
            )
            .ok()?;
        Some(ModelSimulationRequest {
            input: ModelCheckInput::source(package),
            packages: binding.packages,
            snapshots: binding.snapshots,
            initial: binding.initial,
            universes: binding.universes,
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: self.limits.model,
                observation: fsl_semantics::model::observation::ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: DEFAULT_MODEL_MAX_CANDIDATES,
                },
                emit: self.limits.package.emit(),
            },
        })
    }

    #[implements("FR-1022-AC-18", "FR-128-AC-20")]
    pub(crate) fn model_system_for<'a>(
        &'a self,
        reference: &fsl_semantics::model::observation::DocumentRef,
        snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
        ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<
        Option<fsl_eval::simulation::model::ModelSystem<'a>>,
        fsl_eval::simulation::ExpansionFailure,
    > {
        let Some(request) = self.simulation_for(reference, snapshots) else {
            return Ok(None);
        };
        match fsl_eval::simulation::model::ModelSystem::new(request, ctx) {
            Ok(system) => Ok(Some(system)),
            Err(fsl_semantics::model::observation::AdmissionFailure::Stopped(stop)) => {
                Err(stop.into())
            }
            Err(_) => Ok(None),
        }
    }

    #[implements("FR-1022-AC-18")]
    /// Bind and return the original initial model's native checked subject.
    pub(crate) fn checked_subject(&self) -> Option<fsl_replay::CheckedSubject<'_>> {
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
    pub(crate) export: Value,
    /// One record per obligation, as the mapper made them.
    pub(crate) records: Vec<crate::Record>,
    /// Typed package/model inputs retained by the same pass for native replay.
    pub(crate) replay: ReplayDerivation,
}

impl Assembled {
    /// Retain the producer result and replay inputs from one re-derivation.
    pub fn new(export: Value, records: Vec<crate::Record>, replay: ReplayDerivation) -> Self {
        Self {
            export,
            records,
            replay,
        }
    }

    /// The ordinary export outcome's export member.
    pub fn export(&self) -> &Value {
        &self.export
    }

    /// One mapper record per obligation.
    pub fn records(&self) -> &[crate::Record] {
        &self.records
    }

    /// Native replay inputs retained by the same pass.
    pub fn replay(&self) -> &ReplayDerivation {
        &self.replay
    }

    /// Remove the original initial observation for a test of missing input.
    #[cfg(feature = "test-support")]
    pub fn without_initial(mut self) -> Self {
        self.replay = self.replay.without_initial();
        self
    }
}
