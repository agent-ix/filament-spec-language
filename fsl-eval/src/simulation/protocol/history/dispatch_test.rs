// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the original native owner rather than a dummy admission.

use super::{admission::ProjectionStop, values::NativeValues};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_package_read::{BarePackage, BareStateClause};

pub(crate) fn funded_clause(
    package: &BarePackage<'_>,
    key: &filament_exact::NodeKey,
    name: &str,
    owner: &DiagnosticBudget,
) -> Result<BareStateClause, BudgetStop> {
    let world = package.world().expect("admitted state world");
    let prepared = NativeValues::new(owner).with_admission(|admission| {
        owner.with_invocation_meter(|meter| {
            package.project_state_clause_with(key, name, &world, meter, admission)
        })
    });
    match prepared {
        Ok(result) => Ok(result.expect("admitted fixture clause")),
        Err(ProjectionStop::Owned(stop)) => Err(stop),
        Err(other) => panic!("unexpected fixture preparation failure: {other:?}"),
    }
}
