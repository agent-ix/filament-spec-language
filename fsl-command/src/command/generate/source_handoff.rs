// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single source-to-I2 handoff retained by the Generate preparation.

use std::sync::Arc;

use filament_contract_model::{
    read_checked_package_bounded, CheckedPackageDispatchResult,
    CheckedPackageEvidenceInsertionError, CheckedPackageReadLimits, CheckedPackageV2,
};
use filament_exact::{Bounds, Stop, StorageBudget};
use fsl_replay_spine::spine::bind::supply_model_admission_documents;
use fsl_replay_spine::spine::{CheckedUnit, EmittedDependencyRefusal, EmittedUnit};
use ix_trace_rs::implements;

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
    pub fn read(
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
