// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the original preparation under the caller's bounds and storage.

use filament_exact::{Bounds, StorageBudget};
use fsl_package_read::{BarePackage, BareProtocolPreparationError, BareStateClause};

pub(crate) fn funded_clause(
    package: &BarePackage<'_>,
    key: &filament_exact::NodeKey,
    name: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<BareStateClause, BareProtocolPreparationError> {
    let world = package.world(bounds, storage)?;
    package.project_state_clause_with(key, name, &world, bounds, storage)
}
