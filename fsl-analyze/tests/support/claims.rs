// SPDX-License-Identifier: AGPL-3.0-or-later
//! The source claims of a checked graph paired with the facts the checker
//! keeps beside them (the replacement of `CheckedProbabilisticModel::claim`).

use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::source::ClaimRef;

/// Every source claim of `graph` with its facts, in claim order.
pub fn claim_refs(graph: &SourceCheckedGraph) -> Vec<ClaimRef<'_>> {
    graph
        .checked()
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
pub fn claim_ref<'g>(graph: &'g SourceCheckedGraph, name: &str) -> ClaimRef<'g> {
    claim_refs(graph)
        .into_iter()
        .find(|claim| claim.name() == name)
        .unwrap_or_else(|| panic!("the graph has a claim named {name}"))
}

/// The facts `graph` keeps beside `protocol`.
///
/// # Panics
///
/// When `protocol` is not a protocol of `graph`.
pub fn protocol_facts<'g>(
    graph: &'g SourceCheckedGraph,
    protocol: &filament_checked::model::protocol::CheckedProtocol,
) -> &'g fsl_semantics::source::ProtocolFacts {
    let index = graph
        .checked()
        .protocols()
        .iter()
        .position(|candidate| candidate.name() == protocol.name())
        .expect("the protocol is a protocol of the graph");
    &graph.protocol_facts()[index]
}
