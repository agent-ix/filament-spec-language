// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow plan values and shape from the admitted package input.

use super::{
    BarePackage, CheckedNodeId, CheckedTimeSourceRef, NodeKey, PackageModelInput,
    PendingPackageForm, StateClauseEntry, ValueType,
};
use crate::context::EvalContext;
use crate::simulation::model::ModelSystem;
use filament_exact::{Bounds, StorageBudget};
use ix_trace_rs::implements;

impl PackageModelInput<'_> {
    /// The one admitted timed projection retained by the original input owner.
    #[cfg(feature = "test-support")]
    #[implements("FR-940-AC-77")]
    pub fn timed_model_nodes(&self) -> &[fsl_package_read::TimedModelNodes] {
        self.unavailable_sources.timed_model_nodes()
    }

    /// The original canonical key owner shared by repeated timed reads.
    #[cfg(feature = "test-support")]
    pub fn timed_model_keys(&self) -> &fsl_package_base::wire_id::WireGraph {
        &self.timed_keys
    }

    /// Read a plan from this input's own admitted graph and world on the
    /// caller's bounds and storage.
    pub fn project_plan(
        &self,
        declaring: &BarePackage<'_>,
        declaration: &CheckedNodeId,
        ctx: &mut EvalContext<'_>,
    ) -> Result<fsl_package_read::BareSynthesis, PendingPackageForm> {
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        self.prepare_node_key(declaring, declaration, bounds, storage)?;
        self.with_plan_projection("plan-synthesis", bounds, storage, |preparation| {
            declaring.project_plan_synthesis_with(
                declaration,
                self.refinement_world(),
                &self.timed_keys,
                preparation,
            )
        })
    }

    /// Select the actual retained world that declares the plan's grammar.
    #[implements("FR-1012-AC-15", "FR-940-AC-67")]
    pub fn plan_view(
        &self,
        projected: &fsl_package_read::BareSynthesis,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<&fsl_semantics::model::normalize::EffectiveView, PendingPackageForm> {
        let models = self.model.normalized_models();
        self.with_plan_projection("plan-model-selection", bounds, storage, |preparation| {
            self.package.plan_model_view(projected, models, preparation)
        })
    }

    /// Select the plan model's native clock from this same prepared model owner.
    pub fn plan_time_source(
        &self,
        synthesis: &fsl_package_read::BareSynthesis,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<&CheckedTimeSourceRef>, crate::simulation::ExpansionFailure> {
        let Some(grammar) = synthesis.grammar() else {
            return Ok(None);
        };
        for source in &self.time_sources {
            if self
                .model
                .direct_dense_model_context(source.model_node(), bounds, storage)
                .map_err(crate::simulation::ExpansionFailure::from_stop)?
                .as_ref()
                == Some(grammar)
            {
                return Ok(Some(source));
            }
        }
        Ok(None)
    }

    /// The authenticated `over` binder of this actual package policy declaration.
    #[implements("FR-1012-AC-15", "FR-940-AC-67")]
    pub fn plan_policy_parameter(
        &self,
        declaration: &CheckedNodeId,
        ctx: &mut EvalContext<'_>,
    ) -> Result<NodeKey, PendingPackageForm> {
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        let parameter =
            self.with_plan_projection("plan-policy-over", bounds, storage, |preparation| {
                self.package
                    .plan_temporal_parameter(declaration, &self.timed_keys, preparation)
            })?;
        self.prepare_node_key(self.package, &parameter, bounds, storage)
    }

    /// Whether the actual policy over type belongs to the selected plan model.
    #[implements("FR-1012-AC-15", "FSpec-FR-806-AC-3", "FR-940-AC-67")]
    pub fn plan_policy_matches_model(
        &self,
        view: &fsl_semantics::model::normalize::EffectiveView,
        over: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, PendingPackageForm> {
        let ValueType::Reference(object) = over else {
            return Ok(false);
        };
        self.with_plan_projection("plan-policy-model", bounds, storage, |preparation| {
            self.package
                .plan_model_contains_object(view, object, preparation)
        })
    }

    /// Admit source-free shape metadata on the original native preparation ledger.
    #[implements("FR-1012-AC-15", "FR-1012-AC-18")]
    pub fn admit_plan_shape(
        &self,
        projected: &fsl_package_read::BareSynthesis,
        view: &fsl_semantics::model::normalize::EffectiveView,
        system: &ModelSystem<'_>,
        source: Option<&CheckedTimeSourceRef>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<filament_checked::model::plan::CheckedPlan, PendingPackageForm> {
        self.with_plan_projection("plan-shape", bounds, storage, |preparation| {
            self.package.admit_plan_shape(
                projected,
                self.refinement_world(),
                view,
                &system.model,
                &self.operations,
                &self.source_probabilistic,
                source,
                preparation,
            )
        })
    }

    /// Read an actual selected operation's state postcondition with its
    /// retained package graph and original native/scalar preparation.
    pub(in crate::simulation::model) fn project_plan_postcondition(
        &self,
        clause: &StateClauseEntry,
        ctx: &mut EvalContext<'_>,
    ) -> Result<fsl_package_read::BareStateClause, PendingPackageForm> {
        self.with_plan_projection(
            "plan-result-postcondition",
            ctx.bounds(),
            ctx.builder(),
            |preparation| {
                self.package.project_plan_postcondition(
                    &clause.identity,
                    &clause.name,
                    self.refinement_world(),
                    &self.timed_keys,
                    preparation,
                )
            },
        )
    }

    #[implements("FSpec-FR-801-AC-3", "FR-940-AC-67")]
    fn with_plan_projection<T>(
        &self,
        form: &'static str,
        bounds: &Bounds,
        storage: &StorageBudget,
        project: impl FnOnce(
            &mut fsl_package_read::input_preparation::InputPreparation<'_>,
        )
            -> Result<T, fsl_package_read::bare_synthesis::PlanSynthesisReadFailure>,
    ) -> Result<T, PendingPackageForm> {
        if !self.original_binding_valid() {
            return Err(PendingPackageForm::InvalidBinding);
        }
        let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
            bounds,
            storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form,
            },
        );
        project(&mut preparation).map_err(|original| match original {
            fsl_package_read::bare_synthesis::PlanSynthesisReadFailure::Input(original) => {
                original.into()
            }
            other => PendingPackageForm::PlanProjection(other),
        })
    }
}
