// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-018 CX-5 and ADR-019 FS-7: the canonical lasso of a fair accepting
//! component, shared by every EN-1 second phase.
//!
//! A [`FairModel`] is one retained product as the fairness kernels read it.
//! The liveness phase (FR-126) and the hyper phase (FR-176) each build their
//! own and take their stem from [`tree_path`] and their loop from
//! [`FairModel::greedy_loop`], so the two return the same canonical lasso for
//! the same graph.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::Cancel;
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::fairness::{
    analyze, Analysis, Constraint, Edge, EdgeLabel, FairnessError, Graph, GraphView, Identity,
    Obligation, Strength, Vertex,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval_kernel::model_check::ordered_frontier::DiscoveryFrontier;
use ix_trace_rs::implements;

use super::graph::{ProductGraph, ProductStateId, RetainedEdge, RetainedGraph};
use super::runtime_contract::{RootOrdinal, StoreError, StoreErrorCode};
use super::store::{ExactKeyBackend, ExactStateStore};
use crate::model_check::refusal::fault;
use fsl_replay_base::model_check::refusal::{LivenessRefusal, ModelCheckRefusal};

/// One step of a loop: the source state and the position of the edge among
/// its outgoing edges.
pub type LoopEdge = (ProductStateId, usize);

/// First-discovery stem held by the same C2 store that supplied the graph IDs.
pub struct DiscoveryStem {
    /// Exact retained root chosen by the first predecessors.
    pub root: ProductStateId,
    /// Position of the root in the producer's original admitted stream.
    pub ordinal: RootOrdinal,
    /// Ordered edge occurrences from the root to the selected position.
    pub edges: Vec<LoopEdge>,
}

/// Read only the first recorded C2 path to a selected witness. The first
/// retained edge for each predecessor/target pair is its discovery occurrence.
#[implements("FR-1097-AC-3", "FR-1097-AC-8")]
pub fn discovery_stem<S, T, F, R, K, B: ExactKeyBackend<K>>(
    graph: &ProductGraph<S, T, F, R>,
    store: &ExactStateStore<K, B>,
    at: ProductStateId,
) -> Result<DiscoveryStem, StoreError> {
    let mut cursor = at;
    let mut edges = Vec::new();
    loop {
        if graph.state(cursor).is_none() {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        let (root, parent) = store.with_predecessor(cursor, |predecessor| {
            (predecessor.root_ordinal(), predecessor.parent())
        })?;
        if let Some(ordinal) = root {
            edges.reverse();
            return Ok(DiscoveryStem {
                root: cursor,
                ordinal,
                edges,
            });
        }
        let parent = parent
            .filter(|parent| parent.index() < cursor.index())
            .ok_or_else(|| StoreError::new(StoreErrorCode::KeyMismatch))?;
        let occurrence = graph
            .outgoing(parent)?
            .position(|edge| edge.target == cursor)
            .ok_or_else(|| StoreError::new(StoreErrorCode::KeyMismatch))?;
        edges
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<LoopEdge>()))?;
        edges.push((parent, occurrence));
        cursor = parent;
    }
}

/// Maps a fair-graph vertex back to the owner-scoped retained state handle.
pub trait ProductStateGraphView: GraphView {
    /// Resolve a fairness vertex to its graph-owned state identity.
    fn product_state_id(&self, vertex: Vertex) -> Option<ProductStateId>;
}

/// The kernels' constraints for `fairness` over `transitions`, the
/// transition identities the graph holds, numbered by `identity`: a `whole`
/// constraint covers every transition of its operation, an `each` constraint
/// is one constraint per such transition (ADR-018 FA-1).
#[allow(
    clippy::result_large_err,
    reason = "ModelCheckRefusal preserves the complete caller-visible failure"
)]
pub fn fairness_constraints(
    system: &ModelSystem<'_>,
    fairness: &[FairnessConstraint],
    transitions: &[ModelTransition],
    identity: impl Fn(&ModelTransition) -> Result<Identity, ModelCheckRefusal>,
) -> Result<Vec<Constraint>, ModelCheckRefusal> {
    let mut constraints = Vec::new();
    for constraint in fairness {
        let strength = Strength::from(constraint.kind());
        let operation = constraint.operation();
        let text = system
            .operation_text(operation.declaring_type(), operation.name())
            .ok_or_else(|| LivenessRefusal::UnknownOperation {
                name: operation.name().to_owned(),
            })?;
        let covered = transitions
            .iter()
            .filter(|transition| transition.operation() == text);
        match constraint.granularity() {
            FairnessGranularity::Whole => {
                let members = covered
                    .map(&identity)
                    .collect::<Result<Vec<_>, ModelCheckRefusal>>()?;
                constraints.push(Constraint::new(strength, members));
            }
            FairnessGranularity::Each => {
                for transition in covered {
                    constraints.push(Constraint::new(strength, [identity(transition)?]));
                }
            }
        }
    }
    Ok(constraints)
}

/// The breadth-first tree path to `at`: the initial state it starts from and
/// the edges that first discovered each state on the way.
pub fn tree_path<S, T, F, R>(
    graph: &RetainedGraph<S, T, F, R>,
    at: ProductStateId,
) -> Option<(ProductStateId, Vec<&RetainedEdge<T>>)> {
    graph.index_of(at)?;
    let mut discovered_by: BTreeMap<ProductStateId, &RetainedEdge<T>> = BTreeMap::new();
    let initial: BTreeSet<ProductStateId> = graph.initial().iter().copied().collect();
    for edge in graph.edges() {
        if !initial.contains(&edge.target) {
            discovered_by.entry(edge.target).or_insert(edge);
        }
    }
    let mut path = Vec::new();
    let mut cursor = at;
    while let Some(edge) = discovered_by.get(&cursor) {
        path.push(*edge);
        cursor = edge.source;
    }
    path.reverse();
    Some((cursor, path))
}

/// One graph as the fairness kernels read it: vertices and edges of the
/// retained states, the model states' enabled identities, the automaton's
/// acceptance sets and the clause's constraints.
pub struct FairModel<G = Graph> {
    /// Fairness graph whose vertex and edge order follows retained discovery order.
    pub graph: G,
    /// Constraints used to classify the graph's accepted components.
    pub constraints: Vec<Constraint>,
}

/// The ordinary fair-cycle conclusion for one explored row product.
pub enum FairCycle {
    /// A fair accepting cycle over completed positions and retained edges.
    Found {
        /// First position of the selected cycle, carrying its C2 owner.
        entry: ProductStateId,
        /// Ordered nonempty cycle, including the edge returning to its entry.
        edges: Vec<LoopEdge>,
    },
    /// Every position was completed and no cycle passed.
    NoFairCycle,
    /// The known completed prefix contains no passing cycle.
    Open,
}

/// Failure to classify or reconstruct a cycle from a retained product.
#[derive(Debug, thiserror::Error)]
pub enum FairCycleError {
    /// The existing SCC or fairness kernel stopped.
    #[error(transparent)]
    Fairness(#[from] FairnessError),
    /// The retained labels, raw enabled sets or witnesses disagree with the graph.
    #[error(transparent)]
    Graph(Box<ModelCheckRefusal>),
}

impl From<ModelCheckRefusal> for FairCycleError {
    fn from(error: ModelCheckRefusal) -> Self {
        Self::Graph(Box::new(error))
    }
}

/// A fairness view over a retained product graph. Edge labels and per-state
/// enabled identities are indexed separately; adjacency remains in the
/// product graph instead of being copied into a second graph.
pub struct RetainedFairGraph<'a, S, T, F, R> {
    graph: &'a RetainedGraph<S, T, F, R>,
    labels: Vec<EdgeLabel>,
    enabled: Vec<BTreeSet<Identity>>,
    acceptance: Vec<BTreeSet<Vertex>>,
    completed_only: bool,
}

impl<'a, S, T, F, R> RetainedFairGraph<'a, S, T, F, R> {
    /// Borrow one retained graph with its edge labels, enabled sets, and accepting states.
    pub fn new(
        graph: &'a RetainedGraph<S, T, F, R>,
        labels: Vec<EdgeLabel>,
        enabled: Vec<BTreeSet<Identity>>,
        acceptance: Vec<BTreeSet<Vertex>>,
    ) -> Self {
        Self {
            graph,
            labels,
            enabled,
            acceptance,
            completed_only: false,
        }
    }

    pub(super) fn closed_ranges(
        graph: &'a RetainedGraph<S, T, F, R>,
        labels: Vec<EdgeLabel>,
        enabled: Vec<BTreeSet<Identity>>,
        acceptance: Vec<BTreeSet<Vertex>>,
    ) -> Self {
        Self {
            completed_only: true,
            ..Self::new(graph, labels, enabled, acceptance)
        }
    }

    fn exposes(&self, vertex: Vertex) -> bool {
        !self.completed_only
            || self
                .graph
                .states()
                .get(vertex.index())
                .is_some_and(|state| state.expanded)
    }
}

#[doc(hidden)]
pub struct RetainedFairEdges<'a, T> {
    edges: &'a [RetainedEdge<T>],
    indices: std::slice::Iter<'a, usize>,
    labels: &'a [EdgeLabel],
}

impl<T> Iterator for RetainedFairEdges<'_, T> {
    type Item = Edge;

    fn next(&mut self) -> Option<Self::Item> {
        let index = *self.indices.next()?;
        let edge = self.edges.get(index)?;
        Some(Edge {
            target: Vertex::new(edge.target.index()),
            label: *self.labels.get(edge.transition)?,
        })
    }
}

impl<S, T, F, R> GraphView for RetainedFairGraph<'_, S, T, F, R> {
    type Edges<'a>
        = RetainedFairEdges<'a, T>
    where
        Self: 'a;

    fn vertex_count(&self) -> usize {
        self.graph.states().len()
    }

    fn edges_from(&self, vertex: Vertex) -> Self::Edges<'_> {
        let id = self
            .graph
            .id_at(vertex.index())
            .expect("fair graph vertices originate from retained states");
        let indices = if self.exposes(vertex) {
            self.graph.outgoing_indices(id)
        } else {
            &[]
        };
        RetainedFairEdges {
            edges: self.graph.edges(),
            indices: indices.iter(),
            labels: &self.labels,
        }
    }

    fn enabled(&self, vertex: Vertex) -> Option<&BTreeSet<Identity>> {
        if !self.exposes(vertex) {
            return None;
        }
        self.enabled.get(vertex.index())
    }

    fn acceptance_sets(&self) -> &[BTreeSet<Vertex>] {
        &self.acceptance
    }
}

impl<S, T, F, R> ProductStateGraphView for RetainedFairGraph<'_, S, T, F, R> {
    fn product_state_id(&self, vertex: Vertex) -> Option<ProductStateId> {
        self.graph.id_at(vertex.index())
    }
}

impl<S, T, F, R> FairModel<RetainedFairGraph<'_, S, T, F, R>> {
    /// Classify completed positions against their raw enabled identities and
    /// select a concrete cycle in ordinary discovery order. Partially expanded
    /// positions do not establish that a fairness obligation was disabled.
    #[implements("FR-1097-AC-11")]
    pub fn accepting_cycle(&self, cancel: &Cancel) -> Result<FairCycle, FairCycleError> {
        let graph = self.graph.graph;
        if self.graph.labels.len() != graph.transitions().len()
            || self.graph.enabled.len() != graph.states().len()
            || self
                .graph
                .acceptance
                .iter()
                .flatten()
                .any(|vertex| !self.graph.contains_vertex(*vertex))
        {
            return Err(fault("fair-product-metadata-matches-retained-graph").into());
        }
        let completed: BTreeSet<_> = graph
            .states()
            .iter()
            .enumerate()
            .filter_map(|(index, state)| state.expanded.then(|| Vertex::new(index)))
            .collect();
        let components = analyze(&self.graph, &completed, &self.constraints, cancel)?;
        let Some(passing) = Analysis::first_fair_in(&components) else {
            return Ok(if completed.len() == graph.states().len() {
                FairCycle::NoFairCycle
            } else {
                FairCycle::Open
            });
        };
        let entry = passing
            .vertices()
            .first()
            .copied()
            .ok_or_else(|| fault("a-component-has-a-vertex"))?;
        let component = passing.vertices().iter().copied().collect();
        let walk = self.greedy_loop(&component, passing.removed(), entry)?;
        let edges = self.loop_edges(&walk)?;
        let entry = graph
            .id_at(entry.index())
            .ok_or_else(|| fault("a-walk-vertex-is-a-retained-state"))?;
        Ok(FairCycle::Found { entry, edges })
    }
}

impl<G: GraphView> FairModel<G> {
    /// The graph's vertices in discovery order.
    pub fn vertices(&self) -> impl Iterator<Item = Vertex> {
        (0..self.graph.vertex_count()).map(Vertex::new)
    }

    /// The retained edges of a walk over the graph, each as its source and
    /// its position among the source's edges (the graph's edges are added in
    /// the retained graph's canonical successor order). A parallel edge with
    /// the same label and target is the first such.
    #[allow(
        clippy::result_large_err,
        reason = "ModelCheckRefusal preserves the complete caller-visible failure"
    )]
    pub fn loop_edges(&self, walk: &[(Vertex, Edge)]) -> Result<Vec<LoopEdge>, ModelCheckRefusal>
    where
        G: ProductStateGraphView,
    {
        self.loop_edges_with(walk, |vertex| self.graph.product_state_id(vertex))
    }

    /// Resolve loop edges with the owner-scoped state identity held by the
    /// retained product behind a projected fairness graph.
    #[allow(
        clippy::result_large_err,
        reason = "ModelCheckRefusal preserves the complete caller-visible failure"
    )]
    pub fn loop_edges_with(
        &self,
        walk: &[(Vertex, Edge)],
        mut product_state_id: impl FnMut(Vertex) -> Option<ProductStateId>,
    ) -> Result<Vec<LoopEdge>, ModelCheckRefusal> {
        walk.iter()
            .map(|(source, edge)| {
                let source_id = product_state_id(*source)
                    .ok_or_else(|| fault("a-walk-vertex-is-a-retained-state"))?;
                let position = self
                    .graph
                    .edges_from(*source)
                    .position(|held| held == *edge)
                    .ok_or_else(|| fault("a-walk-edge-is-a-graph-edge"))?;
                Ok((source_id, position))
            })
            .collect()
    }

    /// ADR-018 CX-5's greedy walk inside `component` from its entry `entry`:
    /// the loop's edges, each with the vertex it leaves. The walk takes no
    /// edge whose identity is in `removed`, the edges the filter's
    /// visibility refinements left out of the passing component (ADR-025
    /// MF-2).
    #[allow(
        clippy::result_large_err,
        reason = "ModelCheckRefusal preserves the complete caller-visible failure"
    )]
    pub fn greedy_loop(
        &self,
        component: &BTreeSet<Vertex>,
        removed: &BTreeSet<Identity>,
        entry: Vertex,
    ) -> Result<Vec<(Vertex, Edge)>, ModelCheckRefusal> {
        let inside = Inside { component, removed };
        let mut open = Open::of(self, &inside);
        open.discharge_vertex(self, entry);
        let mut walk = Vec::new();
        let mut current = entry;
        while !open.is_empty() {
            let path = self
                .nearest(&inside, current, &open)
                .ok_or_else(|| fault("a-passing-component-discharges-every-obligation"))?;
            for (from, edge) in &path {
                open.discharge_edge(self, edge.label);
                open.discharge_vertex(self, edge.target);
                current = edge.target;
                walk.push((*from, *edge));
            }
        }
        if current != entry || walk.is_empty() {
            let back = self
                .shortest_return(&inside, current, entry)
                .ok_or_else(|| fault("a-component-vertex-lies-on-a-cycle-through-the-entry"))?;
            walk.extend(back);
        }
        Ok(walk)
    }

    /// The shortest path inside `component` from `from` to the nearest
    /// vertex or edge that discharges an open obligation, ties broken by the
    /// canonical order of the path's transitions (breadth-first order over
    /// edges in canonical successor order).
    fn nearest(
        &self,
        inside: &Inside<'_>,
        from: Vertex,
        open: &Open,
    ) -> Option<Vec<(Vertex, Edge)>> {
        let mut parent: BTreeMap<Vertex, (Vertex, usize)> = BTreeMap::new();
        let mut distance: BTreeMap<Vertex, usize> = BTreeMap::from([(from, 0)]);
        let mut queue = VecDeque::from([from]);
        // Candidates of the least length so far: the vertex the path reaches
        // and, for an edge obligation, the position of its final edge.
        let mut best: Option<usize> = None;
        let mut candidates: Vec<(Vertex, Option<usize>)> = Vec::new();
        while let Some(vertex) = queue.pop_front() {
            let reached = *distance.get(&vertex)?;
            if best.is_some_and(|length| reached > length) {
                break;
            }
            let mut consider = |length: usize, candidate: (Vertex, Option<usize>)| {
                match best {
                    Some(least) if length > least => return,
                    Some(least) if length < least => candidates.clear(),
                    _ => {}
                }
                best = Some(length);
                candidates.push(candidate);
            };
            if vertex != from && open.discharged_by_vertex(self, vertex) {
                consider(reached, (vertex, None));
            }
            for (position, edge) in self.graph.edges_from(vertex).enumerate() {
                if !inside.keeps(&edge) {
                    continue;
                }
                if open.discharged_by_edge(self, edge.label) {
                    consider(reached + 1, (vertex, Some(position)));
                }
                if let std::collections::btree_map::Entry::Vacant(slot) =
                    distance.entry(edge.target)
                {
                    slot.insert(reached + 1);
                    parent.insert(edge.target, (vertex, position));
                    queue.push_back(edge.target);
                }
            }
        }
        let mut chosen: Option<Vec<(Vertex, usize)>> = None;
        for (end, last) in candidates {
            let mut path = self.climb(&parent, from, end)?;
            if let Some(position) = last {
                path.push((end, position));
            }
            let ordinals = |path: &[(Vertex, usize)]| -> Vec<usize> {
                path.iter().map(|(_, position)| *position).collect()
            };
            if chosen
                .as_deref()
                .is_none_or(|kept| ordinals(&path) < ordinals(kept))
            {
                chosen = Some(path);
            }
        }
        self.edges_of(&chosen?)
    }

    /// The tree path from `from` to `end` as (vertex, edge position) pairs.
    fn climb(
        &self,
        parent: &BTreeMap<Vertex, (Vertex, usize)>,
        from: Vertex,
        end: Vertex,
    ) -> Option<Vec<(Vertex, usize)>> {
        let mut path = Vec::new();
        let mut cursor = end;
        while cursor != from {
            let (before, position) = *parent.get(&cursor)?;
            path.push((before, position));
            cursor = before;
        }
        path.reverse();
        Some(path)
    }

    fn edges_of(&self, path: &[(Vertex, usize)]) -> Option<Vec<(Vertex, Edge)>> {
        path.iter()
            .map(|(vertex, position)| {
                self.graph
                    .edges_from(*vertex)
                    .nth(*position)
                    .map(|edge| (*vertex, edge))
            })
            .collect()
    }

    /// The shortest path inside `component` that leaves `from` along at
    /// least one edge and ends at `entry`: the walk's way back, or the
    /// shortest cycle through `entry` when `from` is `entry`.
    fn shortest_return(
        &self,
        inside: &Inside<'_>,
        from: Vertex,
        entry: Vertex,
    ) -> Option<Vec<(Vertex, Edge)>> {
        let mut parent: BTreeMap<Vertex, (Vertex, usize)> = BTreeMap::new();
        let mut seen: BTreeSet<Vertex> = BTreeSet::from([from]);
        let mut queue = VecDeque::from([from]);
        while let Some(vertex) = queue.pop_front() {
            for (position, edge) in self.graph.edges_from(vertex).enumerate() {
                if !inside.keeps(&edge) {
                    continue;
                }
                if edge.target == entry {
                    let mut path = self.climb(&parent, from, vertex)?;
                    path.push((vertex, position));
                    return self.edges_of(&path);
                }
                if seen.insert(edge.target) {
                    parent.insert(edge.target, (vertex, position));
                    queue.push_back(edge.target);
                }
            }
        }
        None
    }
}

/// A passing component's subgraph: its vertices, and the edge identities
/// the filter removed from it.
struct Inside<'a> {
    component: &'a BTreeSet<Vertex>,
    removed: &'a BTreeSet<Identity>,
}

impl Inside<'_> {
    /// Whether the walk may take `edge` out of a vertex of the component.
    fn keeps(&self, edge: &Edge) -> bool {
        self.component.contains(&edge.target)
            && match edge.label {
                EdgeLabel::Transition(identity) => !self.removed.contains(&identity),
                EdgeLabel::Stutter => true,
            }
    }
}

/// The obligations of a component not yet discharged (CX-5, ADR-019 FS-7):
/// one state of each acceptance set, for each weak constraint an edge that
/// takes it or a state that disables it, for each strong constraint enabled
/// at some state of the component an edge that takes it, and for each
/// visibility constraint a kept edge of the component loads (ADR-025 MF-2)
/// an edge that takes it.
struct Open {
    sets: BTreeSet<usize>,
    constraints: BTreeSet<usize>,
}

impl Open {
    /// The obligations of the component `inside`: a strong constraint
    /// enabled at no state of it, and a visibility constraint whose loads no
    /// kept edge of it takes, have none.
    fn of<G: GraphView>(model: &FairModel<G>, inside: &Inside<'_>) -> Self {
        let owed = |constraint: &Constraint| match constraint.obligation() {
            Obligation::Enablement(Strength::Weak) => true,
            Obligation::Enablement(Strength::Strong) => inside.component.iter().any(|vertex| {
                model
                    .graph
                    .enabled(*vertex)
                    .and_then(|enabled| constraint.is_enabled_in(enabled))
                    == Some(true)
            }),
            Obligation::Visibility { .. } => inside.component.iter().any(|vertex| {
                model
                    .graph
                    .edges_from(*vertex)
                    .any(|edge| inside.keeps(&edge) && constraint.is_owed_by(edge.label))
            }),
        };
        Self {
            sets: (0..model.graph.acceptance_sets().len()).collect(),
            constraints: model
                .constraints
                .iter()
                .enumerate()
                .filter(|(_, constraint)| owed(constraint))
                .map(|(index, _)| index)
                .collect(),
        }
    }

    fn is_empty(&self) -> bool {
        self.sets.is_empty() && self.constraints.is_empty()
    }

    /// Whether `vertex` discharges the obligation of `constraint`: a weak
    /// constraint is disabled there. A strong constraint is never discharged
    /// by a state.
    fn disabled_at<G: GraphView>(model: &FairModel<G>, constraint: usize, vertex: Vertex) -> bool {
        match (
            model.constraints.get(constraint),
            model.graph.enabled(vertex),
        ) {
            // Only an enablement weak constraint is discharged by a state.
            (Some(constraint), Some(enabled)) => {
                constraint.obligation() == &Obligation::Enablement(Strength::Weak)
                    && constraint.is_enabled_in(enabled) == Some(false)
            }
            _ => false,
        }
    }

    fn discharged_by_vertex<G: GraphView>(&self, model: &FairModel<G>, vertex: Vertex) -> bool {
        self.sets.iter().any(|set| {
            model
                .graph
                .acceptance_sets()
                .get(*set)
                .is_some_and(|members| members.contains(&vertex))
        }) || self
            .constraints
            .iter()
            .any(|constraint| Self::disabled_at(model, *constraint, vertex))
    }

    fn discharged_by_edge<G: GraphView>(&self, model: &FairModel<G>, label: EdgeLabel) -> bool {
        self.constraints.iter().any(|constraint| {
            model
                .constraints
                .get(*constraint)
                .is_some_and(|constraint| constraint.is_taken_by(label))
        })
    }

    fn discharge_vertex<G: GraphView>(&mut self, model: &FairModel<G>, vertex: Vertex) {
        self.sets.retain(|set| {
            !model
                .graph
                .acceptance_sets()
                .get(*set)
                .is_some_and(|members| members.contains(&vertex))
        });
        self.constraints
            .retain(|constraint| !Self::disabled_at(model, *constraint, vertex));
    }

    fn discharge_edge<G: GraphView>(&mut self, model: &FairModel<G>, label: EdgeLabel) {
        self.constraints.retain(|constraint| {
            !model
                .constraints
                .get(*constraint)
                .is_some_and(|constraint| constraint.is_taken_by(label))
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Cancel;
    use fsl_eval::fairness::{analyze, Analysis};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-3", "FR-1097-AC-8")]
    fn qsl5113_c5_c2_stem_uses_the_first_edge_occurrence() -> Result<(), StoreError> {
        use crate::model_check::runtime_contract::{CheckedStepDiscovery, Insertion, OrderedEdges};

        let mut discovery = ExactStateStore::<[u8; 1]>::new(2);
        discovery.start_queue(None);
        let mut graph = ProductGraph::<(), u8, (), ()>::for_discovery(&discovery);
        let prepared_root = graph.prepare_discovered_position(None, (), ())?;
        let Insertion::New(root) = discovery.discover_root_bytes(b"a".as_slice(), || Ok(*b"a"))?
        else {
            panic!("root publishes");
        };
        prepared_root.commit(root);
        let prepared_child = graph
            .prepare_discovered_position(Some(root), (), ())?
            .with_edge(root, 1)?;
        let CheckedStepDiscovery::New(child, ()) =
            discovery.discover_successor_by(root, None, b"b".as_slice(), || Ok((*b"b", ())))?
        else {
            panic!("child publishes");
        };
        prepared_child.commit(child);
        graph.append_edge(root, root, 0)?;
        graph.append_edge(root, child, 2)?;
        graph.append_edge(child, root, 3)?;
        assert!(matches!(
            discovery_stem(&graph, &discovery, child),
            Err(error) if error.code == StoreErrorCode::KeyMismatch
        ));
        graph.close_discovered_position(root, Vec::new())?;
        discovery.finish_parent(root)?;
        let stem = discovery_stem(&graph, &discovery, child)?;
        assert_eq!(stem.root, root);
        assert_eq!(stem.ordinal, RootOrdinal(0));
        assert_eq!(stem.edges, [(root, 1)]);
        Ok(())
    }

    #[test]
    #[trace("FR-1097-AC-11")]
    #[trace("TC-3319", "FR-1097-AC-3", "FR-1097-AC-11")]
    fn qsl5113_c5_scc_closes_only_completed_parents_and_uses_raw_enabledness() {
        use crate::model_check::runtime_contract::{Insertion, OrderedEdges};
        use crate::model_check::store::ExactStateStore;

        type TestGraph = ProductGraph<(), EdgeLabel, (), ()>;

        fn view(
            graph: &TestGraph,
            required: Identity,
            constraint: Constraint,
        ) -> FairModel<RetainedFairGraph<'_, (), EdgeLabel, (), ()>> {
            FairModel {
                graph: graph.fairness_view(
                    vec![EdgeLabel::Stutter; 3],
                    vec![BTreeSet::from([required]), BTreeSet::new()],
                    vec![BTreeSet::from([Vertex::new(1)])],
                ),
                constraints: vec![constraint],
            }
        }

        let mut discovery = ExactStateStore::<[u8; 1]>::new(2);
        discovery.start_queue(None);
        let mut graph = TestGraph::for_discovery(&discovery);
        let [first, second] = [b"a", b"b"].map(|key| {
            let prepared = graph
                .prepare_discovered_position(None, (), ())
                .expect("reserve root payload");
            let Insertion::New(id) = discovery
                .discover_root_bytes(key.as_slice(), || Ok(*key))
                .expect("root admitted")
            else {
                panic!("root has its own identity");
            };
            prepared.commit(id);
            id
        });
        for (from, to) in [(first, second), (first, second), (second, first)] {
            graph
                .append_edge(from, to, EdgeLabel::Stutter)
                .expect("ordered edge retained");
        }
        graph
            .close_discovered_position(first, Vec::new())
            .expect("first graph range is sealed");
        discovery
            .finish_parent(first)
            .expect("first C2 parent closes");
        let required = Identity::new(7);
        let weak = view(&graph, required, Constraint::weak([required]));
        assert_eq!(weak.graph.edges_from(Vertex::new(1)).count(), 0);
        assert!(weak.graph.enabled(Vertex::new(1)).is_none());
        assert!(matches!(
            weak.accepting_cycle(&Cancel::new()),
            Ok(FairCycle::Open),
        ));
        graph
            .close_discovered_position(second, Vec::new())
            .expect("second graph range is sealed");
        discovery
            .finish_parent(second)
            .expect("second C2 parent closes");
        let FairCycle::Found { entry, edges } =
            view(&graph, required, Constraint::weak([required]))
                .accepting_cycle(&Cancel::new())
                .expect("weak fairness analysis completes")
        else {
            panic!("the required action is not continuously enabled")
        };
        assert_eq!(entry, first);
        assert_eq!(edges, [(first, 0), (second, 0)]);
        let FairCycle::Found {
            entry: repeated_entry,
            edges: repeated_edges,
        } = view(&graph, required, Constraint::weak([required]))
            .accepting_cycle(&Cancel::new())
            .expect("the repeated retained BFS has the same lasso")
        else {
            panic!("the repeated retained graph has the same passing cycle");
        };
        assert_eq!(repeated_entry, entry);
        assert_eq!(repeated_edges, edges);
        assert!(matches!(
            view(&graph, required, Constraint::strong([required])).accepting_cycle(&Cancel::new()),
            Ok(FairCycle::NoFairCycle),
        ));
    }

    /// CX-5 tie: from the entry v0, edge 0 reaches v1 (an acceptance-set
    /// state) and edge 1 takes the weak constraint; both obligations are at
    /// distance 1 and edge 0 is canonically first, so the walk is
    /// v0 v1 v0 v2 v0, not the edge obligation first.
    #[trace("TC-521")]
    #[test]
    fn a_vertex_obligation_ties_an_edge_obligation_at_the_same_distance() {
        let id0 = Identity::new(0);
        let id1 = Identity::new(1);
        let mut graph = Graph::new();
        let v0 = graph.add_vertex([id0, id1]);
        let v1 = graph.add_vertex([id0, id1]);
        let v2 = graph.add_vertex([id0, id1]);
        for (from, to, label) in [(v0, v1, id0), (v0, v2, id1), (v1, v0, id0), (v2, v0, id0)] {
            graph
                .add_edge(from, to, EdgeLabel::Transition(label))
                .expect("both vertices exist");
        }
        graph.add_acceptance_set([v1]).expect("v1 exists");
        let model = FairModel {
            graph,
            constraints: vec![Constraint::weak([id1])],
        };
        let component: BTreeSet<Vertex> = [v0, v1, v2].into_iter().collect();
        let walk = model
            .greedy_loop(&component, &BTreeSet::new(), v0)
            .expect("a walk exists");
        let targets: Vec<usize> = walk.iter().map(|(_, edge)| edge.target.index()).collect();
        assert_eq!(targets, [1, 0, 2, 0]);
    }

    /// ADR-025 MF-2 in CX-5: thread `b`'s loads of `l` are identities 10
    /// (stale) and 11 (mo-last); 20 is another step. The accepting `v0` has a
    /// stale self-loop, canonically its first edge, and the cycle
    /// `v0 -> v1 -> v0` loads nothing. The filter removes the stale load and
    /// passes the rest, and the walk takes only the kept edges: never the
    /// stale self-loop, whose loop would be unfair.
    #[trace("TC-673", "FR-228-AC-6")]
    #[test]
    fn the_walk_takes_no_edge_a_visibility_refinement_removed() {
        let (stale, fresh, other) = (Identity::new(10), Identity::new(11), Identity::new(20));
        let mut graph = Graph::new();
        let v0 = graph.add_vertex([stale, fresh, other]);
        let v1 = graph.add_vertex([other]);
        for (from, to, label) in [(v0, v0, stale), (v0, v1, other), (v1, v0, other)] {
            graph
                .add_edge(from, to, EdgeLabel::Transition(label))
                .expect("both vertices exist");
        }
        graph.add_acceptance_set([v0]).expect("v0 exists");
        let model = FairModel {
            graph,
            constraints: vec![Constraint::visibility([stale, fresh], [fresh])],
        };
        let all: BTreeSet<Vertex> = model.graph.vertices().collect();
        let analyses =
            analyze(&model.graph, &all, &model.constraints, &Cancel::new()).expect("the filter");
        let passing = Analysis::first_fair_in(&analyses).expect("a fair component");
        assert!(passing.removed().contains(&stale));
        let component: BTreeSet<Vertex> = passing.vertices().iter().copied().collect();
        let walk = model
            .greedy_loop(&component, passing.removed(), v0)
            .expect("a walk exists");
        let labels: Vec<EdgeLabel> = walk.iter().map(|(_, edge)| edge.label).collect();
        assert_eq!(
            labels,
            [EdgeLabel::Transition(other), EdgeLabel::Transition(other)]
        );
    }

    /// ADR-025 MF-2: a stale self-loop on an accepting state, with nothing
    /// else, holds no fair cycle, so the filter yields no counterexample.
    #[trace("TC-673", "FR-228-AC-3")]
    #[test]
    fn a_stale_self_loop_on_an_accepting_state_is_no_counterexample() {
        let (stale, fresh) = (Identity::new(10), Identity::new(11));
        let mut graph = Graph::new();
        let v0 = graph.add_vertex([stale, fresh]);
        graph
            .add_edge(v0, v0, EdgeLabel::Transition(stale))
            .expect("v0 exists");
        graph.add_acceptance_set([v0]).expect("v0 exists");
        let constraints = [Constraint::visibility([stale, fresh], [fresh])];
        let analyses = analyze(&graph, &BTreeSet::from([v0]), &constraints, &Cancel::new())
            .expect("the filter");
        assert!(Analysis::first_fair_in(&analyses).is_none());
    }

    /// FR-228-AC-8: a strong constraint (identity 9, enabled only at state
    /// 0) and a failing pair (stale `1 -> 2`) refine in one step; the second
    /// pair (stale `3 -> 3`, fresh `3 -> 4`) still loads `{3, 4}`, so the
    /// walk from the accepting state 3 discharges it by the fresh load and
    /// the loop is `3 -> 4 -> 3`.
    #[trace("TC-673", "FR-228-AC-8")]
    #[test]
    fn the_walk_discharges_a_pair_the_passing_component_still_loads() {
        let id = Identity::new;
        let mut graph = Graph::new();
        let vertices: Vec<Vertex> = (0..5)
            .map(|index| graph.add_vertex(if index == 0 { vec![id(9)] } else { vec![] }))
            .collect();
        for (from, to, label) in [
            (0, 1, 20),
            (1, 0, 21),
            (1, 2, 10),
            (2, 3, 22),
            (3, 1, 23),
            (3, 3, 12),
            (3, 4, 13),
            (4, 3, 24),
        ] {
            graph
                .add_edge(
                    vertices[from],
                    vertices[to],
                    EdgeLabel::Transition(id(label)),
                )
                .expect("both vertices exist");
        }
        graph
            .add_acceptance_set([vertices[3]])
            .expect("vertex 3 exists");
        let model = FairModel {
            graph,
            constraints: vec![
                Constraint::strong([id(9)]),
                Constraint::visibility([id(10)], [id(11)]),
                Constraint::visibility([id(12), id(13)], [id(13)]),
            ],
        };
        let all: BTreeSet<Vertex> = model.graph.vertices().collect();
        let analyses =
            analyze(&model.graph, &all, &model.constraints, &Cancel::new()).expect("the filter");
        let passing = Analysis::first_fair_in(&analyses).expect("a fair component");
        let component: BTreeSet<Vertex> = passing.vertices().iter().copied().collect();
        assert_eq!(component, BTreeSet::from([vertices[3], vertices[4]]));
        let walk = model
            .greedy_loop(&component, passing.removed(), vertices[3])
            .expect("a walk exists");
        let path: Vec<(usize, usize)> = walk
            .iter()
            .map(|(from, edge)| (from.index(), edge.target.index()))
            .collect();
        assert_eq!(path, [(3, 4), (4, 3)]);
    }
}
