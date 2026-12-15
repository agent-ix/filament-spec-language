// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run the same state evaluator over caller-funded test preparation.

use super::*;

/// Exercise original preparation and evaluation with separate charge logs.
#[doc(hidden)]
pub fn evaluate_funded_state_clause(
    package: &BarePackage<'_>,
    name: &str,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    owner: &fsl_foundation::budget::DiagnosticBudget,
    meter: &mut Meter,
) -> Result<(fsl_package_read::BareStateClause, Evaluation), fsl_foundation::budget::BudgetStop> {
    let clause =
        crate::simulation::protocol::funded_clause(package, &observations.clause, name, owner)?;
    let world = package.world().expect("admitted state world");
    let result = run_state_clause(
        package,
        &clause,
        observations,
        world.types(),
        meter,
        None,
        &mut fsl_foundation::native_allocation::NoQuotaReservation,
    )
    .expect("funded clause reaches evaluation");
    Ok((clause, result.evaluation))
}
