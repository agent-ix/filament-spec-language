// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check candidate continuity with the checker's own fair-cycle kernel.
use super::scc::{has_fair_cycle, ProductGraph};
use fsl_eval::context::EvalContext;
use fsl_eval::fairness::{Constraint, EdgeLabel, Identity, Vertex};
use fsl_replay_base::refinement::vocabulary::{
    CandidateFairState, CandidateFairStep, CandidateLivenessError,
};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Check whether a concrete lasso has a coherent fair hidden-candidate run.
///
/// `positions` contains the candidate states and per-candidate enabled sets
/// at each lasso position. `steps[position]` contains only candidate edges
/// compatible with the concrete edge at that position. The resulting graph
/// preserves candidate continuity; it never unions taken/enabled facts across
/// incompatible candidates.
pub fn candidate_lasso_has_fair_run(
    positions: &[Vec<CandidateFairState>],
    steps: &[Vec<CandidateFairStep>],
    constraints: &[Constraint],
    exec: &EvalContext<'_>,
) -> Result<bool, CandidateLivenessError> {
    candidate_lasso_has_fair_run_inner(positions, steps, None, constraints, exec)
}

/// Check a fair candidate run that also traverses at least one marked edge
/// infinitely often.
pub fn candidate_lasso_has_fair_run_with_recurring_edge(
    positions: &[Vec<CandidateFairState>],
    steps: &[Vec<CandidateFairStep>],
    recurring: &[Vec<bool>],
    constraints: &[Constraint],
    exec: &EvalContext<'_>,
) -> Result<bool, CandidateLivenessError> {
    candidate_lasso_has_fair_run_inner(positions, steps, Some(recurring), constraints, exec)
}

#[implements(
    "FR-899-AC-2",
    "FR-899-AC-6",
    "FR-899-AC-7",
    "FR-899-AC-8",
    "FR-899-AC-9",
    "FSpec-FR-740-AC-5",
    "FR-145-AC-9"
)]
fn candidate_lasso_has_fair_run_inner(
    positions: &[Vec<CandidateFairState>],
    steps: &[Vec<CandidateFairStep>],
    recurring: Option<&[Vec<bool>]>,
    constraints: &[Constraint],
    exec: &EvalContext<'_>,
) -> Result<bool, CandidateLivenessError> {
    if positions.is_empty() || positions.len() != steps.len() {
        return Err(CandidateLivenessError::InvalidGraph);
    }
    if recurring.is_some_and(|edges| {
        edges.len() != steps.len()
            || edges
                .iter()
                .zip(steps)
                .any(|(marked, rows)| marked.len() != rows.len())
    }) {
        return Err(CandidateLivenessError::InvalidGraph);
    }
    let recurring_identity = Identity::new(u64::MAX);
    let mut graph = ProductGraph::<usize>::new();
    let mut vertices = BTreeMap::<(usize, usize), (Vec<u8>, Vertex)>::new();
    for (position, candidates) in positions.iter().enumerate() {
        for candidate in candidates {
            let enabled = candidate
                .enabled
                .iter()
                .copied()
                .chain(recurring.is_some().then_some(recurring_identity));
            let vertex = graph
                .add_state(graph.len(), enabled)
                .map_err(|_| CandidateLivenessError::InvalidGraph)?;
            if vertices
                .insert(
                    (position, candidate.ordinal),
                    (candidate.key.clone(), vertex),
                )
                .is_some()
            {
                return Err(CandidateLivenessError::InvalidGraph);
            }
        }
    }
    for (position, rows) in steps.iter().enumerate() {
        let next_position = (position + 1) % positions.len();
        for (row_index, row) in rows.iter().enumerate() {
            let from = vertices
                .get(&(position, row.pre_candidate))
                .filter(|(key, _)| *key == row.pre_state)
                .map(|(_, vertex)| *vertex)
                .ok_or(CandidateLivenessError::InvalidGraph)?;
            let to = vertices
                .get(&(next_position, row.post_candidate))
                .filter(|(key, _)| *key == row.post_state)
                .map(|(_, vertex)| *vertex)
                .ok_or(CandidateLivenessError::InvalidGraph)?;
            // The edge runs through its intermediate configurations, each a
            // vertex enabling what the protocol enables there.
            let label = |transition: Option<Identity>| {
                transition.map_or(EdgeLabel::Stutter, EdgeLabel::Transition)
            };
            let mut source = from;
            let mut leaving = label(row.transition);
            for hop in &row.interior {
                let middle = graph
                    .add_state(graph.len(), hop.enabled.iter().copied())
                    .map_err(|_| CandidateLivenessError::InvalidGraph)?;
                graph
                    .add_edge(source, middle, leaving)
                    .map_err(|_| CandidateLivenessError::InvalidGraph)?;
                source = middle;
                leaving = label(hop.transition);
            }
            let is_recurring = recurring
                .and_then(|edges| edges.get(position))
                .and_then(|edges| edges.get(row_index))
                .copied()
                .unwrap_or(false);
            if recurring.is_some() {
                let middle = graph
                    .add_state(graph.len(), [recurring_identity])
                    .map_err(|_| CandidateLivenessError::InvalidGraph)?;
                graph
                    .add_edge(source, middle, leaving)
                    .map_err(|_| CandidateLivenessError::InvalidGraph)?;
                graph
                    .add_edge(
                        middle,
                        to,
                        if is_recurring {
                            EdgeLabel::Transition(recurring_identity)
                        } else {
                            EdgeLabel::Stutter
                        },
                    )
                    .map_err(|_| CandidateLivenessError::InvalidGraph)?;
            } else {
                graph
                    .add_edge(source, to, leaving)
                    .map_err(|_| CandidateLivenessError::InvalidGraph)?;
            }
        }
    }
    let initial = vertices
        .iter()
        .filter_map(|((position, _), (_, vertex))| (*position == 0).then_some(*vertex));
    let mut reachable = BTreeSet::new();
    let mut queue: VecDeque<_> = initial.collect();
    while let Some(vertex) = queue.pop_front() {
        if !reachable.insert(vertex) {
            continue;
        }
        queue.extend(graph.edges_from(vertex).iter().map(|edge| edge.target));
    }
    let mut constraints = constraints.to_vec();
    if recurring.is_some() {
        constraints.push(crate::certificate::fairness::enablement_constraint(
            filament_semantic_value::fairness::FairnessKind::Strong,
            [recurring_identity],
        ));
    }
    has_fair_cycle(&graph, &reachable, &constraints, exec)
        .map_err(CandidateLivenessError::Fairness)
}
