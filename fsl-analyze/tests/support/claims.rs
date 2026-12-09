// SPDX-License-Identifier: AGPL-3.0-or-later
//! The source claims of a checked graph paired with the facts the checker
//! keeps beside them (the replacement of `CheckedProbabilisticModel::claim`).

use fsl_replay::ClaimRef;
use fsl_semantics::CheckedGraph;

/// Every source claim of `graph` with its facts, in claim order.
pub fn claim_refs(graph: &CheckedGraph) -> Vec<ClaimRef<'_>> {
    graph
        .probabilistic_model()
        .claims()
        .iter()
        .zip(graph.probabilistic_facts().claims())
        .map(|(claim, facts)| ClaimRef::new(claim, facts))
        .collect()
}

/// The source claim of `graph` named `name`, with its facts.
///
/// # Panics
///
/// When the graph has no claim of that name.
pub fn claim_ref<'g>(graph: &'g CheckedGraph, name: &str) -> ClaimRef<'g> {
    claim_refs(graph)
        .into_iter()
        .find(|claim| claim.name() == name)
        .unwrap_or_else(|| panic!("the graph has a claim named {name}"))
}
