// SPDX-License-Identifier: AGPL-3.0-or-later
//! Restore the selected dense type environment during package preparation.

use std::collections::BTreeMap;

use filament_exact::UnitId;
use fsl_package_read::{BareSelectionFailure, BareStateObjectFailure, BareWorld};
use fsl_semantics::source::ModelTimeSource;
use fsl_semantics::model::state::StateModel;
#[cfg(test)]
use ix_trace_rs::implements;

#[cfg(test)]
use super::dense_limits_tests::{Observer, Stage};
use super::PendingPackageForm;

#[implements("FR-940-AC-67", "FR-940-AC-78")]
#[cfg(test)]
pub(super) fn restore(
    world: &mut BareWorld,
    model: &mut StateModel,
    sources: &[ModelTimeSource],
    units: &BTreeMap<String, UnitId>,
    budget: &filament_contract_model::NativeJoinBudget,
    #[cfg(test)] observer: Option<&mut Observer<'_>>,
) -> Result<(), PendingPackageForm> {
    use filament_contract_model::CheckedTraversalBudget;
    #[cfg(test)]
    let mut observer = observer;
    #[cfg(test)]
    if let Some(observer) = observer.as_deref_mut() {
        observer(Stage::Before, model, sources, budget);
    }
    let result = world.read_dense_model_data_bounded(
        model,
        sources,
        units,
        budget.bounds(),
        budget.storage(),
    );
    #[cfg(test)]
    if let Some(observer) = observer {
        let stage = if result.is_ok() {
            Stage::Admitted
        } else {
            Stage::Refused
        };
        observer(stage, model, sources, budget);
    }
    result.map_err(|failure| match failure {
        BareStateObjectFailure::Native(failure) => {
            PendingPackageForm::World(Box::new(BareSelectionFailure::NativeJoin(Box::new(failure))))
        }
        BareStateObjectFailure::Stopped(stop) => stop.into(),
        BareStateObjectFailure::Admission(failure) => PendingPackageForm::Model(failure),
        BareStateObjectFailure::Assembly(refusal) => PendingPackageForm::Operations(refusal),
    })
}

pub(super) fn restore_bounded(
    world: &mut BareWorld,
    model: &mut StateModel,
    sources: &[ModelTimeSource],
    units: &BTreeMap<String, UnitId>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<(), PendingPackageForm> {
    world
        .read_dense_model_data_bounded(model, sources, units, bounds, storage)
        .map_err(|failure| match failure {
            BareStateObjectFailure::Native(failure) => PendingPackageForm::World(Box::new(
                BareSelectionFailure::NativeJoin(Box::new(failure)),
            )),
            BareStateObjectFailure::Stopped(stop) => stop.into(),
            BareStateObjectFailure::Admission(failure) => PendingPackageForm::Model(failure),
            BareStateObjectFailure::Assembly(refusal) => PendingPackageForm::Operations(refusal),
        })
}
