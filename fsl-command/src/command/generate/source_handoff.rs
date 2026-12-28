// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single source-to-I2 handoff retained by the Generate preparation.

use std::sync::Arc;

use filament_contract_model::{
    read_checked_package_bounded, CheckedPackageDispatchResult,
    CheckedPackageEvidenceInsertionError, CheckedPackageReadLimits, CheckedPackageV2,
};
use filament_exact::{Bounds, Stop, StorageBudget};
use fsl_replay::spine::{self, CompileRefusal, FrontEndFailure, ProfileCheckFailure};
use fsl_replay_spine::spine::bind::supply_model_admission_documents;
use fsl_replay_spine::spine::{
    CheckedUnit, EmittedDependencyRefusal, EmittedUnit, ProfileCatalogInput, UnitCheckOptions,
};
use ix_trace_rs::implements;

use super::GenerateSourceInputs;

impl GenerateSourceInputs {
    /// Complete the original source acquisition once using this request's inputs and limits.
    #[implements("FSpec-FR-834-AC-1", "FSpec-FR-840-AC-6")]
    pub fn acquire(&mut self) -> Result<GenerateSourceHandoff, GenerateSourceAcquisitionRefusal> {
        use GenerateSourceAcquisitionRefusal as Refusal;
        let parsed = self
            .take_parsed_program()
            .ok_or(Refusal::ParseUnavailable)?
            .map_err(Refusal::FrontEnd)?;
        let (bounds, storage) = (&self.bounds, &self.storage);
        let limits = self.spine_limits();
        let models = spine::select(
            &parsed,
            self.model_packages(),
            limits.model,
            bounds,
            storage,
        )
        .map_err(Refusal::FrontEnd)?
        .into_value();
        let selections = self
            .clocks()
            .map(|clocks| spine::request_check_selections(clocks, &parsed))
            .unwrap_or_default();
        let mut options = UnitCheckOptions::new(
            self.package_name().to_owned(),
            &models,
            self.dependency_input(),
            *limits,
            bounds,
            storage,
        );
        options.refinement_internals = self.refinement_internals();
        options.temporal_selections = &selections;
        options.clocks = self.clocks();
        options.check_mode = Some(self.check_mode());
        options.integer_division = self.integer_division().copied();
        let checked = spine::check_with_profile_catalog(
            &parsed,
            ProfileCatalogInput {
                catalog: self.extension_catalog(),
                limits: *self.profile_limits(),
            },
            options,
        )
        .map_err(Refusal::Profile)?
        .into_value();
        let clocks = self
            .clocks()
            .map(|clocks| spine::request_package_selections(clocks, &checked, &[&parsed]))
            .transpose()
            .map_err(Refusal::PackageSelections)?
            .unwrap_or_default();
        let emitted = spine::package_with_temporal_selections(
            &checked,
            &clocks,
            limits.package,
            bounds.cancel(),
        )
        .map_err(Refusal::FrontEnd)?
        .into_value();
        GenerateSourceHandoff::read(checked, emitted, bounds, storage).map_err(Refusal::Handoff)
    }
}

/// A failure of the original source-backed Generate acquisition.
#[derive(Debug)]
pub enum GenerateSourceAcquisitionRefusal {
    /// The request has no remaining admitted S1/S2 parse.
    ParseUnavailable,
    /// One of S1/S2, model selection or E4 refused.
    FrontEnd(FrontEndFailure),
    /// The registered-profile closure or S3 check refused.
    Profile(ProfileCheckFailure),
    /// The checked source's package clock selections could not be prepared.
    PackageSelections(Box<CompileRefusal>),
    /// Strict admission could not retain the original source package.
    Handoff(GenerateSourceHandoffRefusal),
}

/// The original checked source, its E4 output and the strict admission of that output.
#[derive(Debug)]
pub struct GenerateSourceHandoff {
    checked: CheckedUnit,
    emitted: EmittedUnit,
    admitted: Arc<CheckedPackageV2>,
}

impl GenerateSourceHandoff {
    /// Admit the original emission exactly once, with the original model and import evidence.
    #[implements("FSpec-FR-840-AC-6", "FSpec-FR-834-AC-6")]
    fn read(
        checked: CheckedUnit,
        emitted: EmittedUnit,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, GenerateSourceHandoffRefusal> {
        use GenerateSourceHandoffRefusal as Refusal;
        bounds.poll().map_err(Refusal::Stopped)?;
        if !emitted.is_emission_of(&checked) {
            return Err(Refusal::ForeignEmission);
        }
        let mut evidence = emitted.evidence().clone();
        supply_model_admission_documents(checked.model_packages(), &mut evidence)
            .map_err(Refusal::ModelEvidence)?;
        emitted
            .supply_admitted_dependencies(&mut evidence, bounds)
            .map_err(Refusal::Dependencies)?;
        let admitted = match read_checked_package_bounded(
            emitted.package().bytes(),
            CheckedPackageReadLimits::bounded(),
            &evidence,
            bounds,
            storage,
        ) {
            CheckedPackageDispatchResult::AdmittedV2(package) => Arc::from(package),
            failure => return Err(Refusal::Admission(failure)),
        };
        check_dependencies(&checked, &emitted, &admitted, bounds)?;
        Ok(Self {
            checked,
            emitted,
            admitted,
        })
    }

    /// The original checked source used by E4.
    pub const fn source_unit(&self) -> &CheckedUnit {
        &self.checked
    }

    /// The original E4 output shared by the caller's existing projection.
    pub const fn emitted(&self) -> &EmittedUnit {
        &self.emitted
    }

    /// Share the original strict admission without another read.
    pub const fn checked_package(&self) -> &Arc<CheckedPackageV2> {
        &self.admitted
    }
}

fn check_dependencies(
    checked: &CheckedUnit,
    emitted: &EmittedUnit,
    admitted: &CheckedPackageV2,
    bounds: &Bounds,
) -> Result<(), GenerateSourceHandoffRefusal> {
    use GenerateSourceHandoffRefusal as Refusal;
    // E4 writes this same direct selection iterator into its lock. I2 retains
    // the exact provided Arc for each lock entry in that order.
    let mut strict = admitted.direct_dependencies();
    for (identity, _) in checked.package().direct_dependency_selections() {
        bounds.poll().map_err(Refusal::Stopped)?;
        let original = emitted
            .admitted_dependency(identity)
            .ok_or(Refusal::ForeignDependencies)?;
        let supplied = strict.next().ok_or(Refusal::ForeignDependencies)?;
        if !std::ptr::eq(original.as_ref(), supplied) {
            return Err(Refusal::ForeignDependencies);
        }
    }
    if strict.next().is_some() {
        return Err(Refusal::ForeignDependencies);
    }
    Ok(())
}

/// A refusal to bind the original source emission to its strict reader admission.
#[derive(Debug)]
pub enum GenerateSourceHandoffRefusal {
    /// This emission comes from a different checked source owner.
    ForeignEmission,
    /// An original model document conflicts with the emitted evidence.
    ModelEvidence(CheckedPackageEvidenceInsertionError),
    /// The emitter's exact import evidence cannot be supplied.
    Dependencies(EmittedDependencyRefusal),
    /// The strict IR reader refused the emitted package.
    Admission(CheckedPackageDispatchResult),
    /// The strict reader's imports differ from the original direct import set.
    ForeignDependencies,
    /// The caller's original execution bounds stopped the handoff.
    Stopped(Stop),
}
