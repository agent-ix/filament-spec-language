// SPDX-License-Identifier: AGPL-3.0-or-later
//! Restore the selected dense type environment during package preparation.

use std::collections::BTreeMap;

use filament_contract_model::NativeJoinBudget;
use filament_exact::{Cancel, UnitId};
use fsl_package_read::{BareSelectionFailure, BareStateObjectFailure, BareWorld};
use fsl_semantics::source::ModelTimeSource;
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::implements;

#[cfg(test)]
use super::dense_limits_tests::{Observer, Stage};
use super::PendingPackageForm;

#[implements("FR-940-AC-67", "FR-940-AC-78")]
pub(super) fn restore(
    world: &mut BareWorld,
    model: &mut StateModel,
    sources: &[ModelTimeSource],
    units: &BTreeMap<String, UnitId>,
    cancel: &Cancel,
    mut budget: Option<&mut NativeJoinBudget>,
    #[cfg(test)] observer: Option<&mut Observer<'_>>,
) -> Result<(), PendingPackageForm> {
    #[cfg(test)]
    let mut observer = observer;
    #[cfg(test)]
    if let Some(observer) = observer.as_deref_mut() {
        observer(Stage::Before, model, sources, budget.as_deref(), cancel);
    }
    let result = world.read_dense_model_data(model, sources, units, cancel, budget.as_deref_mut());
    #[cfg(test)]
    if let Some(observer) = observer {
        let stage = if result.is_ok() {
            Stage::Admitted
        } else {
            Stage::Refused
        };
        observer(stage, model, sources, budget.as_deref(), cancel);
    }
    result.map_err(|failure| match failure {
        BareStateObjectFailure::Native(failure) => {
            PendingPackageForm::World(Box::new(BareSelectionFailure::NativeJoin(failure)))
        }
        BareStateObjectFailure::Admission(failure) => PendingPackageForm::Model(failure),
        BareStateObjectFailure::Assembly(refusal) => PendingPackageForm::Operations(refusal),
    })
}
