// SPDX-License-Identifier: AGPL-3.0-or-later
//! The lookups by identity the model-based test makes on the checked graph.

use filament_checked::model::state_clause::CheckedStateClause;
use filament_checked::CheckedGraph;
use filament_exact::NodeKey;
use fsl_package_base::CheckedPackage;

/// The state clause of `graph` whose identity is `identity`.
pub(super) fn state_clause_of<'g>(
    graph: &'g CheckedGraph,
    identity: &NodeKey,
) -> Option<&'g CheckedStateClause> {
    graph
        .state_clauses()
        .iter()
        .find(|clause| clause.identity() == identity)
}

/// The declared name of the function `identity` of `package`.
pub(super) fn function_name(package: &CheckedPackage, identity: &NodeKey) -> Option<String> {
    package
        .checked()
        .functions()
        .function_by_identity(identity)
        .map(|function| function.name().to_owned())
}
