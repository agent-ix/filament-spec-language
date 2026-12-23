// SPDX-License-Identifier: AGPL-3.0-or-later
//! Imported clauses retain the same admitted owner as the model input.

use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, StorageBudget};
use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
use fsl_package_read::{
    BareImportedOperationClause, BarePackage, BareWorld, ImportedClauseFailure,
};
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::implements;

use super::super::ModelSystem;
use super::{ModelCheckInput, PackageModelInput, PendingPackageForm};
use crate::value::OperationClause;

#[implements("FR-1039-AC-19", "FR-940-AC-77")]
pub(super) fn state_clauses(
    package: &BarePackage<'_>,
    model: &StateModel,
    keys: &fsl_package_base::wire_id::WireGraph,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<fsl_package_read::BareStateClauseDeclaration>, PendingPackageForm> {
    let mut preparation = InputPreparation::new(
        bounds,
        storage,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "model-state-clause-declarations",
        },
    );
    package
        .state_clause_declarations_in_model(model, keys, &mut preparation)
        .map_err(package_form)
}

#[implements("FR-940-AC-85")]
pub(super) fn prepare(
    package: &BarePackage<'_>,
    model: &StateModel,
    world: &BareWorld,
    keys: &fsl_package_base::wire_id::WireGraph,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<BareImportedOperationClause>, PendingPackageForm> {
    let mut preparation = InputPreparation::new(
        bounds,
        storage,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "imported-operation-clauses",
        },
    );
    package
        .imported_operation_clauses(model, world, keys, &mut preparation)
        .map_err(package_form)
}

pub(super) fn package_form(failure: ImportedClauseFailure) -> PendingPackageForm {
    match failure {
        ImportedClauseFailure::Preparation(stop) => stop.into(),
        ImportedClauseFailure::Selection(failure) => PendingPackageForm::World(Box::new(failure)),
        ImportedClauseFailure::Use(failure) => PendingPackageForm::ImportedUse(Box::new(failure)),
    }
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

/// An admitted native frame with its exact declaring operation and selected context.
pub struct PackageOperationFrame<'a> {
    context: &'a filament_exact::EffectiveId,
    frame: filament_exact::NodeKey,
    operation: &'a filament_checked::model::operation::OperationDeclaration,
    owner: &'a filament_checked::key::DeclarationKey,
}

impl PackageOperationFrame<'_> {
    /// The frame facts for the invocation admission owner.
    pub fn facts(&self) -> fsl_semantics::model::observation::BorrowedFrameFacts<'_> {
        fsl_semantics::model::observation::BorrowedFrameFacts {
            context: self.context,
            frame: &self.frame,
            operation: self.operation,
        }
    }

    /// The original declaration that owns this frame and its imported clauses.
    pub fn owner(&self) -> &filament_checked::key::DeclarationKey {
        self.owner
    }

    /// Evaluate the resolved frame of the admitted invocation.
    ///
    /// # Errors
    /// An evaluation fault or an invocation admitted for a different frame.
    #[implements("FR-1039-AC-19")]
    pub fn evaluate(
        &self,
        invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
        ctx: &crate::context::EvalContext<'_>,
    ) -> Result<crate::value::FrameEvaluation, filament_eval::CallFailure> {
        crate::value::evaluate_bound_frame(&self.frame, self.operation.effect(), invocation, ctx)
    }
}

impl PackageModelInput<'_> {
    /// Resolve the effective operation in the selecting context and read its
    /// declaring frame from the admitted package.
    ///
    /// # Errors
    /// The original package selection, budget or cancellation failure.
    #[implements("FR-1039-AC-19")]
    pub fn operation_frame<'a>(
        &'a self,
        context: &'a filament_exact::EffectiveId,
        name: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<PackageOperationFrame<'a>>, PendingPackageForm> {
        use filament_checked::model::operation::OperationLookup;

        let mut preparation = InputPreparation::new(
            bounds,
            storage,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "frame-effective-operation",
            },
        );
        let preparation = &mut preparation;
        let selecting = preparation.copy_effective(context)?;
        let resolved =
            self.operations
                .resolve(self.world.types(), selecting, name, bounds, storage)?;
        let OperationLookup::Declared {
            declaring,
            operation,
        } = resolved
        else {
            return Ok(None);
        };
        let Some(owner) = self
            .model
            .declaration_key_with_work(&declaring, &mut |_| preparation.poll())
            .map_err(InputPreparationFailure::from)?
        else {
            return Ok(None);
        };
        let Some(node) = self
            .package
            .operation_frame_node(owner, name, preparation)
            .map_err(package_form)?
        else {
            return Ok(None);
        };
        let frame = self
            .timed_keys
            .try_key_native(node, preparation)
            .map_err(InputPreparationFailure::from)?;
        Ok(Some(PackageOperationFrame {
            owner,
            context,
            frame,
            operation,
        }))
    }

    /// The imported operation clauses prepared once from the admitted package.
    #[implements("FR-1039-AC-19")]
    pub fn imported_clauses(&self) -> &[BareImportedOperationClause] {
        &self.imported_clauses
    }

    /// Evaluate an admitted operation clause with this input's world and clock table.
    ///
    /// # Errors
    /// An internal fault in the invocation or its checked clause.
    #[implements("FR-1039-AC-19")]
    pub fn evaluate_imported_clause(
        &self,
        clause: &BareImportedOperationClause,
        observations: &fsl_semantics::model::observation::OperationContractObservations,
        ctx: &mut crate::context::EvalContext<'_>,
    ) -> Result<filament_eval::Evaluation, filament_semantic_value::catalog::InternalFault> {
        OperationClause::Package {
            clause,
            world: &self.world,
            clocks: self.clock_declarations.as_ref(),
        }
        .evaluate(observations, ctx)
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
