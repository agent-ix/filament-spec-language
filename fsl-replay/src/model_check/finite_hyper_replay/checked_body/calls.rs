// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned selection of actual checked local and imported function bodies.

use filament_checked::model::function::FunctionState;
use filament_exact::NodeKey;
use filament_semantic_value::catalog::InternalFault;
use fsl_semantics::CheckedGraph;

/// Read a checked call's actual body, slots, parameters and formed-unit table.
pub(super) fn local(
    graph: &CheckedGraph,
    function: usize,
) -> Result<FunctionState<'_>, InternalFault> {
    graph
        .function_state(function)
        .ok_or_else(|| InternalFault::new("S6a", "evaluation-callable-unresolved"))
}

/// Resolve the structural imported identity in the checked closure, retaining the
/// declaring graph for every node and nested call evaluated in the callee.
pub(super) fn imported<'a>(
    graph: &'a CheckedGraph,
    callee: &NodeKey,
    function: usize,
) -> Result<(&'a CheckedGraph, FunctionState<'a>), InternalFault> {
    let library = graph
        .scope()
        .imported_graph(callee)
        .ok_or_else(|| InternalFault::new("S6a", "evaluation-imported-graph-unresolved"))?;
    let body = local(library, function)?;
    Ok((library, body))
}
