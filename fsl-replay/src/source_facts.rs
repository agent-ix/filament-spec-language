// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lookup of the FSL-owned source facts the checker keeps beside each
//! provider clause record, by the clause's checked identity.

use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use fsl_semantics::check::{HyperClauseFacts, TemporalClauseFacts};
use fsl_semantics::CheckedGraph;

/// The facts the graph keeps beside temporal clause `node`.
pub(crate) fn temporal_clause_facts<'g>(
    graph: &'g CheckedGraph,
    node: &CheckedTemporalClauseNode,
) -> Option<&'g TemporalClauseFacts> {
    let index = graph
        .temporal_clauses()
        .iter()
        .position(|candidate| candidate.identity() == node.identity())?;
    graph.temporal_clause_facts().get(index)
}

/// The facts the graph keeps beside hyper clause `clause`.
pub(crate) fn hyper_clause_facts<'g>(
    graph: &'g CheckedGraph,
    clause: &CheckedHyperClause,
) -> Option<&'g HyperClauseFacts> {
    let index = graph
        .hyper_clauses()
        .iter()
        .position(|candidate| candidate.name() == clause.name() && candidate.occurrence() == clause.occurrence())?;
    graph.hyper_clause_facts().get(index)
}
