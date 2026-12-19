// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run the same state evaluator over caller-funded test preparation.

use super::*;

/// Exercise original preparation under the caller's diagnostic owner and
/// evaluation under the execution context.
#[doc(hidden)]
pub fn evaluate_funded_state_clause(
    package: &BarePackage<'_>,
    name: &str,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    owner: &fsl_foundation::budget::DiagnosticBudget,
    ctx: &mut EvalContext<'_>,
) -> Result<(fsl_package_read::BareStateClause, Evaluation), fsl_foundation::budget::BudgetStop> {
    let clause =
        crate::simulation::protocol::funded_clause(package, &observations.clause, name, owner)?;
    let world = package.world().expect("admitted state world");
    let result = run_state_clause(package, &clause, observations, world.types(), ctx, None)
        .expect("funded clause reaches evaluation");
    Ok((clause, result.evaluation))
}
