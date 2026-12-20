// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-338 "Protocol non-progress acceptance": the closure checker's own
//! search for a fair loop of steps that do not count, over the product states
//! that hold an interval debt open (FR-1051-AC-2).
//!
//! The checker numbers the transitions, builds its own product graph and
//! asks its own fair-component traversal ([`fair_component_vertices`]) for
//! the vertices of every fair component. It shares no derivation with the
//! producer's `fsl_eval` zero-progress analysis.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::protocol::CheckedProtocolFairness;
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_eval::context::EvalContext;

use fsl_eval::fairness::{EdgeLabel, FairnessError, Identity, Vertex};
use fsl_eval::simulation::ConstraintError;
use fsl_foundation::diagnostic::EncodingRefusal;

use crate::certificate::protocol_fairness::ClauseConstraints;
use crate::certificate::scc::{fair_component_vertices, ProductGraph};

/// Why the checker's search for a fair loop could not run to an answer.
#[derive(Debug)]
pub(super) enum ZeroProgressStop {
    /// The clause's fairness constraints did not resolve: a transition has no
    /// canonical encoding, or a constraint names an operation the subject does
    /// not admit.
    Constraint(ConstraintError),
    /// The route's cancellation or deadline stopped the search.
    Cancelled,
    /// The graph the search built is malformed.
    Graph,
}

/// The states of a product that hold an interval debt open and the steps
/// between them that do not count.
pub(super) struct ZeroGraph<S: ClauseConstraints> {
    transitions: Vec<S::TransitionId>,
    numbers: BTreeMap<Vec<u8>, usize>,
    enabled: Vec<Vec<usize>>,
    edges: Vec<(usize, usize, usize)>,
}

impl<S: ClauseConstraints> ZeroGraph<S> {
    pub(super) const fn new() -> Self {
        Self {
            transitions: Vec::new(),
            numbers: BTreeMap::new(),
            enabled: Vec::new(),
            edges: Vec::new(),
        }
    }

    /// The number of `transition`, assigned on first sight by its canonical
    /// bytes.
    fn number(
        &mut self,
        system: &S,
        transition: &S::TransitionId,
    ) -> Result<usize, EncodingRefusal> {
        let key = system.transition_key(transition)?;
        let next = self.transitions.len();
        let number = *self.numbers.entry(key).or_insert(next);
        if number == next {
            self.transitions.push(transition.clone());
        }
        Ok(number)
    }

    /// Add a state that enables `enabled`, and return its number.
    pub(super) fn vertex<'t>(
        &mut self,
        system: &S,
        enabled: impl IntoIterator<Item = &'t S::TransitionId>,
    ) -> Result<usize, EncodingRefusal>
    where
        S::TransitionId: 't,
    {
        let mut numbers = BTreeSet::new();
        for transition in enabled {
            numbers.insert(self.number(system, transition)?);
        }
        self.enabled.push(numbers.into_iter().collect());
        Ok(self.enabled.len() - 1)
    }

    /// Add the step `transition` from state `from` to state `to`.
    pub(super) fn edge(
        &mut self,
        system: &S,
        from: usize,
        to: usize,
        transition: &S::TransitionId,
    ) -> Result<(), EncodingRefusal> {
        let number = self.number(system, transition)?;
        self.edges.push((from, to, number));
        Ok(())
    }

    /// The state numbers of every component of the graph that holds a cycle
    /// fair under the subject's scheduler constraints and the `authored`
    /// ones (ADR-019 FS-6); empty when no cycle is fair.
    pub(super) fn fair_states(
        self,
        system: &S,
        context: &S::Context,
        authored: &[FairnessConstraint],
        authored_targets: &[CheckedProtocolFairness],
        exec: &EvalContext<'_>,
    ) -> Result<BTreeSet<usize>, ZeroProgressStop> {
        if self.edges.is_empty() {
            return Ok(BTreeSet::new());
        }
        let identity = |number: usize| Identity::new(u64::try_from(number).unwrap_or(u64::MAX));
        let mut graph = ProductGraph::<usize>::new();
        let mut vertices = Vec::with_capacity(self.enabled.len());
        for (state, enabled) in self.enabled.iter().enumerate() {
            let vertex = graph
                .add_state(state, enabled.iter().map(|number| identity(*number)))
                .map_err(|_| ZeroProgressStop::Graph)?;
            vertices.push(vertex);
        }
        let vertex = |number: usize| vertices.get(number).copied().ok_or(ZeroProgressStop::Graph);
        for (from, to, number) in &self.edges {
            graph
                .add_edge(
                    vertex(*from)?,
                    vertex(*to)?,
                    EdgeLabel::Transition(identity(*number)),
                )
                .map_err(|_| ZeroProgressStop::Graph)?;
        }
        let numbers = &self.numbers;
        let constraints = system
            .resolve(
                context,
                authored,
                authored_targets,
                &self.transitions,
                &|transition| {
                    let key = system.transition_key(transition)?;
                    Ok(numbers.get(&key).map(|number| identity(*number)))
                },
            )
            .map_err(ZeroProgressStop::Constraint)?;
        let all: BTreeSet<Vertex> = vertices.iter().copied().collect();
        match fair_component_vertices(&graph, &all, &constraints, exec) {
            Ok(fair) => Ok(fair.iter().map(|vertex| vertex.index()).collect()),
            Err(FairnessError::Cancelled) => Err(ZeroProgressStop::Cancelled),
            Err(FairnessError::UnknownVertex { .. } | FairnessError::EmptyLoop) => {
                Err(ZeroProgressStop::Graph)
            }
        }
    }
}
