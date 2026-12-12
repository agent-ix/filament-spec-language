// SPDX-License-Identifier: AGPL-3.0-or-later
//! Which `match` conjuncts a checked hyper clause carries.

use filament_checked::model::hyper::CheckedHyperClause;

/// Whether `clause` has a `match` conjunct that reads universal variables
/// only, source-checked or read from a package.
pub(crate) fn has_universal_match(clause: &CheckedHyperClause) -> bool {
    !clause.mu_universal().is_empty() || !clause.package_steps().mu_universal().is_empty()
}

/// Whether `clause` has a `match` conjunct that reads an existential
/// variable, source-checked or read from a package.
pub(crate) fn has_existential_match(clause: &CheckedHyperClause) -> bool {
    !clause.mu_existential().is_empty() || !clause.package_steps().mu_existential().is_empty()
}
