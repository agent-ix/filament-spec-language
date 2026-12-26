// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run the same state evaluator over caller-bounded test preparation.

use super::*;

/// Exercise original preparation under the caller's bounds and storage owner
/// and evaluation under the execution context.
///
/// # Errors
///
/// The preparation refusal or stop, unchanged.
///
/// # Panics
///
/// When a prepared clause does not reach evaluation.
#[doc(hidden)]
pub fn evaluate_funded_state_clause(
    package: &BarePackage<'_>,
    name: &str,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    (bounds, storage): (&filament_exact::Bounds, &filament_exact::StorageBudget),
    ctx: &mut EvalContext<'_>,
) -> Result<
    (fsl_package_read::BareStateClause, Evaluation),
    fsl_package_read::BareProtocolPreparationError,
> {
    let clause = crate::simulation::protocol::funded_clause(
        package,
        &observations.clause,
        name,
        bounds,
        storage,
    )?;
    let world = package.world(ctx.bounds(), ctx.builder())?;
    let result = run_state_clause(
        package,
        &clause,
        observations,
        world.types(),
        ctx,
        None,
        filament_eval::SessionLimits::default(),
    )
        .expect("funded clause reaches evaluation");
    Ok((clause, result.evaluation))
}
