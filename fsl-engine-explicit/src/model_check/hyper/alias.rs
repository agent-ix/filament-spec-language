// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-173 "Event-position form": a trace variable ranges over the executions
//! of its own model, so each alias of a clause over several selected models
//! gets a [`ModelSystem`] over that model alone, started from the part of the
//! request's initial states that model owns.
//!
//! A request's snapshot document spans the selected models: it holds the
//! populations of every one. Scoped model admission validates those original
//! bytes before excluding populations belonging to another selected model.

use filament_checked::model::hyper::CheckedHyperClause;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSimulationRequest, ModelSystem};

use fsl_semantics::model::observation::{AdmissionFailure, DocumentProvision};
use ix_trace_rs::implements;

/// The original snapshot documents retained for each scoped alias of `clause`:
/// `None` when the unit selects only one model. Scoped admission checks every
/// original population before excluding known sibling models.
#[must_use]
#[implements("FR-173-AC-6", "FR-106-AC-3")]
pub fn alias_provisions(
    simulation: &ModelSimulationRequest<'_>,
    clause: &CheckedHyperClause,
) -> Vec<Option<DocumentProvision>> {
    clause
        .identity()
        .aliases()
        .iter()
        .map(|_| {
            (simulation.input.model_selections.len() > 1).then(|| simulation.snapshots.clone())
        })
        .collect()
}

/// The system of alias `alias`: over its own model, started from `provision`
/// (from [`alias_provisions`]) when the unit selects several.
///
/// # Errors
///
/// As [`ModelSystem::for_alias`].
pub fn alias_system<'p>(
    simulation: &ModelSimulationRequest<'p>,
    provision: Option<&'p DocumentProvision>,
    alias: &str,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelSystem<'p>, AdmissionFailure> {
    let mut request = simulation.clone();
    if let Some(provision) = provision {
        request.snapshots = provision;
    }
    ModelSystem::for_alias(request, alias, ctx)
}

/// Build a subject using a package clause's exact model-root mapping when present.
#[implements("FR-173-AC-6")]
pub(super) fn alias_system_for_clause<'p>(
    simulation: &ModelSimulationRequest<'p>,
    provision: Option<&'p DocumentProvision>,
    clause: &CheckedHyperClause,
    alias: &str,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelSystem<'p>, AdmissionFailure> {
    let mut request = simulation.clone();
    if let Some(provision) = provision {
        request.snapshots = provision;
    }
    let evaluator_clause = clause;
    match clause.package_subject_models() {
        Some(models) => ModelSystem::for_hyper_alias_with_package_models(
            request,
            evaluator_clause,
            alias,
            models,
            ctx,
        ),
        None => ModelSystem::for_hyper_alias(request, evaluator_clause, alias, ctx),
    }
}
