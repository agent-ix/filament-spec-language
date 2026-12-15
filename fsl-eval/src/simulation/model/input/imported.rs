// SPDX-License-Identifier: AGPL-3.0-or-later
//! Imported clauses retain the same admitted owner as the model input.

use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::Cancel;
use fsl_package_read::input_preparation::InputPreparation;
use fsl_package_read::{
    BareImportedOperationClause, BarePackage, BareWorld, ImportedClauseFailure,
};
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::implements;

use super::super::ModelSystem;
use super::{ModelCheckInput, PackageModelInput, PendingPackageForm};
use crate::value::OperationClause;

#[implements("FR-940-AC-85")]
pub(super) fn prepare(
    package: &BarePackage<'_>,
    model: &StateModel,
    world: &BareWorld,
    keys: &fsl_package_base::wire_id::WireGraph,
    budget: Option<&mut NativeJoinBudget>,
    cancel: &Cancel,
) -> Result<Vec<BareImportedOperationClause>, PendingPackageForm> {
    let mut preparation = InputPreparation::new(
        budget,
        cancel,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "imported-operation-clauses",
        },
    );
    package
        .imported_operation_clauses(model, world, keys, &mut preparation)
        .map_err(|failure| match failure {
            ImportedClauseFailure::Preparation(stop) => stop.into(),
            ImportedClauseFailure::Selection(failure) => {
                PendingPackageForm::World(Box::new(failure))
            }
            ImportedClauseFailure::Use(failure) => {
                PendingPackageForm::ImportedUse(Box::new(failure))
            }
        })
}

impl<'a> ModelCheckInput<'a> {
    /// A modified public input cannot shed its operation clauses by losing
    /// the authenticated package owner during model construction.
    #[implements("FR-940-AC-61", "FR-940-AC-85")]
    pub(in super::super) fn operation_package_owner(
        &self,
    ) -> Result<
        Option<&'a PackageModelInput<'a>>,
        fsl_semantics::model::observation::AdmissionFailure,
    > {
        let owner = self.package_owner();
        if owner.is_none()
            && self
                .package_owner
                .is_some_and(|input| !input.imported_clauses.is_empty())
        {
            return Err(super::super::fault(
                "imported-operation-clauses-retain-their-package-owner",
            ));
        }
        Ok(owner)
    }
}

impl<'a> ModelSystem<'a> {
    #[implements("FR-940-AC-85")]
    pub(in super::super) fn operation_clauses(&self) -> impl Iterator<Item = OperationClause<'a>> {
        let source = self.source_package().into_iter().flat_map(|package| {
            package
                .checked()
                .operation_clauses()
                .iter()
                .map(move |clause| OperationClause::Source(package, clause))
        });
        let admitted = self.original_package_owner.into_iter().flat_map(|owner| {
            owner
                .imported_clauses
                .iter()
                .map(move |clause| OperationClause::Package {
                    clause,
                    world: &owner.world,
                    clocks: owner.clock_declarations.as_ref(),
                })
        });
        source.chain(admitted)
    }
}
