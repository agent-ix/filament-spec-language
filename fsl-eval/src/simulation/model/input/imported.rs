// SPDX-License-Identifier: AGPL-3.0-or-later
//! Imported clauses retain the same admitted owner as the model input.

use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::Cancel;
use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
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
        .map_err(package_form)
}

fn package_form(failure: ImportedClauseFailure) -> PendingPackageForm {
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
    facts: fsl_semantics::model::observation::FrameFacts,
    owner: &'a filament_checked::key::DeclarationKey,
    owner_form: filament_contract_model::ModelForm,
}

impl PackageOperationFrame<'_> {
    /// The frame facts for the invocation admission owner.
    pub fn facts(&self) -> &fsl_semantics::model::observation::FrameFacts {
        &self.facts
    }

    /// The original declaration that owns this frame and its imported clauses.
    pub fn owner(&self) -> &filament_checked::key::DeclarationKey {
        self.owner
    }

    /// The admitted kind of this frame's declaring model node.
    pub fn owner_form(&self) -> filament_contract_model::ModelForm {
        self.owner_form
    }

    /// Evaluate the resolved frame of the admitted invocation.
    ///
    /// # Errors
    /// An evaluation fault or an invocation admitted for a different frame.
    #[implements("FR-1039-AC-19")]
    pub fn evaluate(
        &self,
        invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
    ) -> Result<crate::value::FrameEvaluation, filament_eval::CallFailure> {
        crate::value::evaluate_bound_frame(
            &self.facts.frame,
            self.facts.operation.declaration.effect(),
            invocation,
        )
    }
}

impl PackageModelInput<'_> {
    /// Resolve the effective operation in the selecting context and read its
    /// declaring frame from the admitted package.
    ///
    /// # Errors
    /// The original package selection, budget or cancellation failure.
    #[implements("FR-1039-AC-19")]
    pub fn operation_frame(
        &self,
        context: filament_exact::EffectiveId,
        name: &str,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Option<PackageOperationFrame<'_>>, PendingPackageForm> {
        use filament_checked::model::operation::OperationLookup;
        use fsl_semantics::model::observation::{FrameFacts, OperationFacts};

        let OperationLookup::Declared {
            declaring,
            operation,
        } = self
            .operations
            .resolve(self.input().types, context.clone(), name)
        else {
            return Ok(None);
        };
        let Some(owner) = self
            .model
            .declaration_key_with_work(&declaring, &mut |units| preparation.work(units.into()))
            .map_err(InputPreparationFailure::from)?
        else {
            return Ok(None);
        };
        let Some((node, owner_form)) = self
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
            owner_form,
            facts: FrameFacts {
                context,
                frame,
                operation: OperationFacts {
                    declaring,
                    declaration: operation.clone(),
                },
            },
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
        meter: &mut filament_exact::Meter,
    ) -> Result<filament_eval::Evaluation, filament_semantic_value::catalog::InternalFault> {
        OperationClause::Package {
            clause,
            world: &self.world,
            clocks: self.clock_declarations.as_ref(),
        }
        .evaluate(observations, meter)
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
