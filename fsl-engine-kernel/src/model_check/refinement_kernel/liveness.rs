// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-143 "Enabled and taken through the mapping" (ADR-018 FA-1, ADR-020
//! CO-2): the classes of the abstract fairness set `F_A`, and when a class is
//! enabled at a mapped state or taken by a step.
//!
//! The producer derives enabled and taken classes while exploring its own
//! retained candidate graph.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::Cancel;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::fairness::{
    analyze, Analysis, Constraint, EdgeLabel, Graph, Identity, Strength, Vertex,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::ProtocolTransition;

use fsl_replay::Taken;

pub(super) use fsl_replay::{CandidateFairState, CandidateFairStep, CandidateLivenessError};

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
    cancel: &Cancel,
) -> Result<bool, CandidateLivenessError> {
    candidate_lasso_has_fair_run_inner(positions, steps, None, constraints, cancel)
}

/// Check a fair candidate run that also traverses at least one marked edge
/// infinitely often.
pub fn candidate_lasso_has_fair_run_with_recurring_edge(
    positions: &[Vec<CandidateFairState>],
    steps: &[Vec<CandidateFairStep>],
    recurring: &[Vec<bool>],
    constraints: &[Constraint],
    cancel: &Cancel,
) -> Result<bool, CandidateLivenessError> {
    candidate_lasso_has_fair_run_inner(positions, steps, Some(recurring), constraints, cancel)
}

fn candidate_lasso_has_fair_run_inner(
    positions: &[Vec<CandidateFairState>],
    steps: &[Vec<CandidateFairStep>],
    recurring: Option<&[Vec<bool>]>,
    constraints: &[Constraint],
    cancel: &Cancel,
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
    let mut graph = Graph::new();
    let mut vertices = BTreeMap::<(usize, usize), (Vec<u8>, Vertex)>::new();
    for (position, candidates) in positions.iter().enumerate() {
        for candidate in candidates {
            let enabled = candidate
                .enabled
                .iter()
                .copied()
                .chain(recurring.is_some().then_some(recurring_identity));
            let vertex = graph.add_vertex(enabled);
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
                let middle = graph.add_vertex(hop.enabled.iter().copied());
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
                let middle = graph.add_vertex([recurring_identity]);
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
        constraints.push(Constraint::new(Strength::Strong, [recurring_identity]));
    }
    let analyses = analyze(&graph, &reachable, &constraints, cancel)
        .map_err(CandidateLivenessError::Fairness)?;
    Ok(Analysis::first_fair_in(&analyses).is_some())
}

/// Producer-owned fairness reading over the original native class data.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AbstractClass(pub fsl_replay::refinement_data::AbstractClassData);

impl AbstractClass {
    /// The index of the class's constraint in `F_A`.
    pub fn constraint(&self) -> usize {
        self.0.constraint
    }

    /// Whether `transition` is of the class.
    #[implements("FR-143-AC-3")]
    pub fn covers(&self, transition: &ModelTransition) -> bool {
        transition.operation() == self.0.operation
            && self
                .0
                .identity
                .as_ref()
                .is_none_or(|identity| identity == transition)
    }

    /// Whether the abstract subject enables the class at a mapped state whose
    /// enabled transition identities are `enabled`.
    #[implements("FR-143-AC-3")]
    pub fn is_enabled_in(&self, enabled: &[ModelTransition]) -> bool {
        enabled.iter().any(|transition| self.covers(transition))
    }

    /// Whether a step that took `taken` takes the class. A `stutter` step
    /// takes none.
    #[implements("FR-143-AC-3")]
    pub fn is_taken_by(&self, taken: &Taken) -> bool {
        match taken {
            Taken::Stutter | Taken::Failing => false,
            Taken::Abstract(transitions) => {
                transitions.iter().any(|transition| self.covers(transition))
            }
            Taken::CandidateSteps(steps) => steps
                .iter()
                .filter_map(|step| step.transition.as_ref())
                .any(|transition| self.covers(transition)),
            Taken::Protocol(transitions) => self.is_taken_along(transitions),
            Taken::ProtocolTraces(traces) => traces
                .iter()
                .any(|trace| self.is_taken_along(&trace.transitions)),
            Taken::ProtocolPathRefs(paths) => paths.iter().any(|path| {
                let mut current = path.tail.as_deref();
                while let Some(node) = current {
                    if node
                        .transition
                        .applied_application()
                        .is_some_and(|transition| self.covers(transition))
                    {
                        return true;
                    }
                    current = node.previous.as_deref();
                }
                self.is_taken_along(&path.seed.transitions)
            }),
        }
    }

    /// Whether a protocol path takes the class: whether one of its steps
    /// applies a transition of it.
    #[implements("FR-143-AC-3")]
    pub fn is_taken_along(&self, path: &[ProtocolTransition]) -> bool {
        path.iter()
            .filter_map(ProtocolTransition::applied_application)
            .any(|transition| self.covers(transition))
    }
}

/// The classes of `fairness`, in its source order and, within an `each`
/// constraint, in the order of `identities`, which are the abstract
/// transition identities the behaviour enables or takes.
///
/// # Errors
///
/// [`InternalFault`] when a constraint names an operation the abstract
/// subject does not declare, which the checked refinement rules out.
#[implements("FR-143-AC-3")]
pub fn abstract_classes(
    system: &ModelSystem<'_>,
    fairness: &[FairnessConstraint],
    identities: &[ModelTransition],
) -> Result<Vec<AbstractClass>, InternalFault> {
    let mut classes = Vec::new();
    for (index, constraint) in fairness.iter().enumerate() {
        let operation = constraint.operation();
        let text = system
            .operation_text(operation.declaring_type(), operation.name())
            .ok_or_else(|| {
                InternalFault::new(
                    "refinement-liveness",
                    "an-abstract-fairness-names-a-declared-operation",
                )
            })?;
        match constraint.granularity() {
            FairnessGranularity::Whole => classes.push(AbstractClass(
                fsl_replay::refinement_data::AbstractClassData {
                    constraint: index,
                    operation: text.to_owned(),
                    identity: None,
                },
            )),
            FairnessGranularity::Each => classes.extend(
                identities
                    .iter()
                    .filter(|transition| transition.operation() == text)
                    .map(|transition| {
                        AbstractClass(fsl_replay::refinement_data::AbstractClassData {
                            constraint: index,
                            operation: text.to_owned(),
                            identity: Some(transition.clone()),
                        })
                    }),
            ),
        }
    }
    Ok(classes)
}

#[cfg(test)]
mod tests {
    use super::AbstractClass;
    use filament_semantic_value::model_transition::ModelTransition;
    use fsl_replay::Taken;
    use ix_trace_rs::trace;

    #[trace("FR-143-AC-3")]
    #[test]
    fn checker_and_kernel_abstract_class_decisions_match_for_the_same_input() {
        let transition = ModelTransition::new(
            "\"operation\"".to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(1024),
        )
        .expect("the transition identity is canonical");
        let class = AbstractClass(fsl_replay::refinement_data::AbstractClassData {
            constraint: 0,
            operation: "\"operation\"".to_owned(),
            identity: Some(transition.clone()),
        });
        let enabled = [transition.clone()];
        let taken_inputs = [
            Taken::Stutter,
            Taken::Abstract(vec![transition.clone()]),
            Taken::CandidateSteps(vec![fsl_replay::CandidateStep {
                pre_candidate: 0,
                pre_state: Vec::new(),
                transition: Some(transition.clone()),
                post_state: Vec::new(),
                post_candidate: 0,
            }]),
            Taken::Failing,
        ];
        let path = [];

        for (taken, expected_taken) in taken_inputs.iter().zip([false, true, true, false]) {
            let checker = fsl_replay::test_support::abstract_class_decisions(
                &class.0,
                &transition,
                &enabled,
                taken,
                &path,
            );
            let kernel = (
                class.covers(&transition),
                class.is_enabled_in(&enabled),
                class.is_taken_by(taken),
                class.is_taken_along(&path),
            );
            assert_eq!(checker, kernel);
            assert_eq!(checker, (true, true, expected_taken, false));
        }
    }
}
