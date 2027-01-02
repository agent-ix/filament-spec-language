// SPDX-License-Identifier: AGPL-3.0-or-later
//! The payload and multiedges of C2-issued product positions.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::mem::size_of;
use std::rc::Rc;

use fsl_eval::fairness::{EdgeLabel, Identity, Vertex};
use fsl_eval::simulation::Permutation;
use ix_trace_rs::implements;

use super::{GraphIdentityStore, ProductStateId, RetainedEdge, RetainedGraph, RetainedState, RetainedSuccessor};
use crate::model_check::fair_walk::RetainedFairGraph;
use crate::model_check::runtime_contract::{OrderedEdges, RootOrdinal, StoreError, StoreErrorCode};
use crate::model_check::store::{
    ExactKeyBackend, ExactKeyFingerprint, ExactStateStore, ExactStoreError, PreparedProductCommit,
    TypedDiscovery, TypedExactKeyBackend,
};

struct StagedProductPosition<S, R> {
    state: S,
    reconstruction: R,
    depth: usize,
    root: bool,
}

struct StagedProductEdge<T> {
    source: ProductStateId,
    transition: T,
}

/// One root transition occurrence, retained separately from product identity.
pub struct ProductRootOccurrence<T> {
    /// C2-issued ordinal of the source model root.
    pub source: RootOrdinal,
    /// C2 product position reached by this ordered root branch.
    pub target: ProductStateId,
    /// Root transition marks and loop metadata.
    pub transition: T,
}

/// A C5 graph position and/or edge staged before C2 returns its stable ID.
/// Dropping this guard drops all pending payloads without publishing graph data.
pub struct PreparedProductPublication<'a, S, T, F, R> {
    graph: &'a mut ProductGraph<S, T, F, R>,
    position: Option<StagedProductPosition<S, R>>,
    edge: Option<StagedProductEdge<T>>,
    root_occurrence: Option<(RootOrdinal, T)>,
}

impl<S, T, F, R> PreparedProductPublication<'_, S, T, F, R> {
    /// Stage an ordered incoming occurrence alongside a pending C5 position.
    pub fn with_edge(mut self, source: ProductStateId, transition: T) -> Result<Self, StoreError> {
        let index = self.graph.open_source_index(source)?;
        self.graph.reserve_edge_storage(index)?;
        self.edge = Some(StagedProductEdge { source, transition });
        Ok(self)
    }

    /// Stage a root transition occurrence on a new root product position.
    pub fn with_root_transition(
        mut self,
        source: RootOrdinal,
        transition: T,
    ) -> Result<Self, StoreError> {
        if !self.position.as_ref().is_some_and(|position| position.root) {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        self.graph
            .root_occurrences
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<ProductRootOccurrence<T>>()))?;
        self.root_occurrence = Some((source, transition));
        Ok(self)
    }

    /// Attach all staged C5 graph data under the C2-issued target ID.
    /// C2 calls this only after its typed publication transaction commits.
    pub fn commit(self, id: ProductStateId) {
        let Self {
            graph,
            position,
            edge,
            root_occurrence,
        } = self;
        if let Some(position) = position {
            graph.graph.insert_product_at(
                id,
                position.state,
                position.reconstruction,
                position.depth,
                position.root,
            );
            graph.pending_outgoing.push(0);
        }
        if let Some(edge) = edge {
            graph
                .open_source_index(edge.source)
                .expect("prepared edge source remains open");
            assert!(graph.graph.index_of(id).is_some());
            graph
                .graph
                .push_edge_reserved(edge.source, id, edge.transition);
        }
        if let Some((source, transition)) = root_occurrence {
            assert!(graph.graph.index_of(id).is_some());
            graph.root_occurrences.push(ProductRootOccurrence {
                source,
                target: id,
                transition,
            });
        }
    }
}

impl<S, T, F, R> PreparedProductCommit for PreparedProductPublication<'_, S, T, F, R> {
    type Output = ();

    fn commit(self, id: ProductStateId) {
        PreparedProductPublication::commit(self, id);
    }
}

/// A staged C5 publication whose equality probe shares the graph with the
/// commit callbacks. No graph borrow crosses the C2 transaction.
pub struct SharedProductPublication<S, T, F, R> {
    graph: Rc<RefCell<ProductGraph<S, T, F, R>>>,
    position: Option<(ProductPositionReservation, S, R)>,
    edge: Option<(ProductEdgeReservation, T)>,
    root: Option<(RootOrdinal, T)>,
    materialized: Option<MaterializedEdge>,
}

struct MaterializedEdge {
    occurrence: usize,
    choice: Option<u128>,
    permutation: Option<Permutation>,
}

impl<S, T, F, R> SharedProductPublication<S, T, F, R> {
    /// Prepare one root branch. Its payload is present only on an exact miss.
    pub fn root(
        graph: Rc<RefCell<ProductGraph<S, T, F, R>>>,
        source: RootOrdinal,
        transition: T,
        position: Option<(S, R)>,
    ) -> Result<Self, StoreError> {
        let mut retained = graph.borrow_mut();
        let position = position.map(|(state, reconstruction)| {
            retained.reserve_position(None).map(|reservation| (reservation, state, reconstruction))
        }).transpose()?;
        retained.reserve_root_occurrence()?;
        drop(retained);
        Ok(Self {
            graph, position, edge: None, root: Some((source, transition)), materialized: None,
        })
    }

    /// Prepare one successor occurrence. Hits reserve the edge alone.
    pub fn step(
        graph: Rc<RefCell<ProductGraph<S, T, F, R>>>,
        source: ProductStateId,
        transition: T,
        position: Option<(S, R)>,
    ) -> Result<Self, StoreError> {
        let mut retained = graph.borrow_mut();
        let position = position.map(|(state, reconstruction)| {
            retained.reserve_position(Some(source)).map(|reservation| (reservation, state, reconstruction))
        }).transpose()?;
        let edge = retained.reserve_outgoing(source)?;
        drop(retained);
        Ok(Self {
            graph, position, edge: Some((edge, transition)), root: None, materialized: None,
        })
    }
}

impl<S, T, F, R> PreparedProductCommit for SharedProductPublication<S, T, F, R> {
    type Output = ProductStateId;

    fn commit(mut self, id: ProductStateId) -> Self::Output {
        let mut graph = self.graph.borrow_mut();
        if let Some((reservation, state, reconstruction)) = self.position.take() {
            graph.commit_reserved_position(reservation, id, state, reconstruction);
        }
        if let Some((reservation, edge)) = self.edge.take() {
            graph.commit_reserved_edge(reservation, id, edge);
            if let Some(metadata) = self.materialized.take() {
                let retained = graph.graph.edges.last_mut().expect("just committed a retained edge");
                retained.occurrence = Some(metadata.occurrence);
                retained.choice = metadata.choice;
                retained.permutation = metadata.permutation;
            }
        }
        if let Some((source, edge)) = self.root.take() {
            graph.commit_reserved_root_occurrence(source, id, edge);
        }
        id
    }
}

impl<S, T, F, R> Drop for SharedProductPublication<S, T, F, R> {
    fn drop(&mut self) {
        if let Some((reservation, _)) = self.edge.take() {
            self.graph.borrow_mut().cancel_reserved_edge(reservation);
        }
    }
}

/// Publish one product branch of the original materialized successor.
/// Equality is checked over the retained payload, while the new payload and
/// ordered edge are staged before the shared C2 transaction commits.
#[implements("FR-1097-AC-8", "FR-1097-AC-11")]
#[allow(clippy::too_many_arguments, reason = "the C2 proof, product identity and commit callbacks are independent")]
pub fn publish_materialized_branch<K, B, Tr, Row, S, T, F, R, E>(
    store: &mut ExactStateStore<K, B>,
    graph: &Rc<RefCell<ProductGraph<S, T, F, R>>>,
    step: &RetainedSuccessor<'_, Tr, Row>,
    fingerprint: u64,
    transition: T,
    permutation: Option<Permutation>,
    mut equals: impl FnMut(&RetainedState<S, F, R>) -> Result<bool, E>,
    prepare: impl FnOnce(&Row) -> Result<(S, R), E>,
    before_commit: impl FnMut() -> Result<(), ExactStoreError<E>>,
) -> Result<TypedDiscovery<ProductStateId>, ExactStoreError<E>>
where
    K: ExactKeyFingerprint,
    B: ExactKeyBackend<K> + TypedExactKeyBackend<K>,
    T: Clone,
    E: From<StoreError>,
{
    let source = step.parent();
    let existing_transition = transition.clone();
    let occurrence = step.occurrence();
    let choice = step.choice();
    let existing_permutation = permutation.clone();
    store.discover_materialized_step_prepared_by_fingerprint(
        step,
        fingerprint,
        |id| {
            let graph = graph.borrow();
            let retained = graph.state(id).ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            equals(retained)
        },
        |_| {
            let mut prepared = SharedProductPublication::step(
                Rc::clone(graph), source, existing_transition, None,
            )?;
            prepared.materialized = Some(MaterializedEdge {
                occurrence, choice, permutation: existing_permutation,
            });
            Ok(prepared)
        },
        |_, child| {
            let position = prepare(child).map_err(ExactStoreError::Projection)?;
            let mut prepared = SharedProductPublication::step(
                Rc::clone(graph), source, transition, Some(position),
            )?;
            prepared.materialized = Some(MaterializedEdge { occurrence, choice, permutation });
            Ok(prepared)
        },
        before_commit,
    )
}

/// Retained graph payloads over positions issued by C2. Mutation is limited
/// to attaching admitted positions, appending ordered edges and closing parents.
pub struct ProductGraph<S, T, F, R> {
    graph: RetainedGraph<S, T, F, R>,
    root_occurrences: Vec<ProductRootOccurrence<T>>,
    pending_outgoing: Vec<usize>,
    pending_edges: usize,
}

/// Capacity reservation for one product position that may be committed by a
/// shared C2 transaction after its exact miss has been established.
#[derive(Debug)]
pub struct ProductPositionReservation {
    owner: u64,
    depth: usize,
    root: bool,
}

/// Reservation for one pending edge occurrence on an open C5 source range.
#[derive(Debug)]
pub struct ProductEdgeReservation {
    owner: u64,
    source: ProductStateId,
}

impl<S, T, F, R> ProductGraph<S, T, F, R> {
    /// Bind graph payloads and edges to the existing C2 discovery owner.
    pub fn for_discovery<K, B: ExactKeyBackend<K>>(store: &ExactStateStore<K, B>) -> Self {
        Self {
            graph: RetainedGraph::empty(store.owner()),
            root_occurrences: Vec::new(),
            pending_outgoing: Vec::new(),
            pending_edges: 0,
        }
    }

    /// Hand the committed materialized graph and its existing C2 predecessor
    /// history to settlement without encoding or rebuilding product keys.
    pub fn into_materialized_graph(
        self,
        store: GraphIdentityStore,
    ) -> Result<RetainedGraph<S, T, F, R>, StoreError> {
        if self.graph.owner != store.owner() || self.pending_edges != 0 {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        let mut graph = self.graph;
        graph.typed_identity = true;
        graph.attach_identity_store(store);
        Ok(graph)
    }

    /// Borrow root occurrences in original C5 branch order. Equal target IDs
    /// remain distinct when their TL transition payloads differ.
    pub fn root_occurrences(&self) -> &[ProductRootOccurrence<T>] {
        &self.root_occurrences
    }

    /// Borrow a retained position and its completion status.
    pub fn state(&self, id: ProductStateId) -> Option<&RetainedState<S, F, R>> {
        self.graph.state(id)
    }

    /// Borrow the product payload used for exact position comparison.
    pub fn payload(&self, id: ProductStateId) -> Option<&S> {
        self.graph.payload(id)
    }

    /// Borrow the ordered range after C2 closes its parent.
    #[implements("FR-1097-AC-3")]
    pub fn outgoing(
        &self,
        source: ProductStateId,
    ) -> Result<impl Iterator<Item = &RetainedEdge<T>>, StoreError> {
        let state = self
            .state(source)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        if !state.expanded {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        Ok(self.graph.outgoing(source))
    }

    /// Lend fairness analysis only the adjacency and enabledness of closed parents.
    pub fn fairness_view(
        &self,
        labels: Vec<EdgeLabel>,
        enabled: Vec<BTreeSet<Identity>>,
        acceptance: Vec<BTreeSet<Vertex>>,
    ) -> RetainedFairGraph<'_, S, T, F, R> {
        RetainedFairGraph::closed_ranges(&self.graph, labels, enabled, acceptance)
    }

    fn reserve_edge_storage(&mut self, index: usize) -> Result<(), StoreError> {
        let edge_growth = self
            .pending_edges
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        let source_growth = self.pending_outgoing[index]
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        self.graph
            .edges
            .try_reserve(edge_growth)
            .map_err(|_| StoreError::allocation(size_of::<RetainedEdge<T>>()))?;
        self.graph
            .transitions
            .try_reserve(edge_growth)
            .map_err(|_| StoreError::allocation(size_of::<T>()))?;
        self.graph.outgoing[index]
            .try_reserve(source_growth)
            .map_err(|_| StoreError::allocation(size_of::<usize>()))
    }

    /// Stage a product position before C2 admission, reserving all graph space.
    /// The pending state and reconstruction stay in the returned guard until
    /// C2 returns a new stable ID. Dropping it leaves no published graph slot.
    pub fn prepare_discovered_position(
        &mut self,
        parent: Option<ProductStateId>,
        state: S,
        reconstruction: R,
    ) -> Result<PreparedProductPublication<'_, S, T, F, R>, StoreError> {
        let (root, depth) = match parent {
            None => (true, 0),
            Some(parent) => {
                let retained = self
                    .graph
                    .state(parent)
                    .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
                let depth = retained
                    .depth
                    .checked_add(1)
                    .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
                (false, depth)
            }
        };
        self.graph
            .states
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<RetainedState<S, F, R>>()))?;
        self.graph
            .outgoing
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<Vec<usize>>()))?;
        self.pending_outgoing
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<usize>()))?;
        if root {
            self.graph
                .initial
                .try_reserve(1)
                .map_err(|_| StoreError::allocation(size_of::<ProductStateId>()))?;
        }
        Ok(PreparedProductPublication {
            graph: self,
            position: Some(StagedProductPosition {
                state,
                reconstruction,
                depth,
                root,
            }),
            edge: None,
            root_occurrence: None,
        })
    }

    /// Reserve a new product position without retaining its payload. This is
    /// used when C2's paired equality and miss callbacks need a read-only
    /// product view and an independently owned prepared commit.
    pub fn reserve_position(
        &mut self,
        parent: Option<ProductStateId>,
    ) -> Result<ProductPositionReservation, StoreError> {
        let (root, depth) = match parent {
            None => (true, 0),
            Some(parent) => {
                let retained = self
                    .graph
                    .state(parent)
                    .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
                let depth = retained
                    .depth
                    .checked_add(1)
                    .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
                (false, depth)
            }
        };
        self.graph
            .states
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<RetainedState<S, F, R>>()))?;
        self.graph
            .outgoing
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<Vec<usize>>()))?;
        self.pending_outgoing
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<usize>()))?;
        if root {
            self.graph
                .initial
                .try_reserve(1)
                .map_err(|_| StoreError::allocation(size_of::<ProductStateId>()))?;
        }
        Ok(ProductPositionReservation {
            owner: self.graph.owner,
            depth,
            root,
        })
    }

    /// Reserve one root occurrence before C2 decides whether its target is
    /// already present or newly admitted.
    pub fn reserve_root_occurrence(&mut self) -> Result<(), StoreError> {
        self.root_occurrences
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<ProductRootOccurrence<T>>()))
    }

    /// Commit a position using capacity reserved before C2 publication.
    ///
    /// The caller must use the matching reservation from `reserve_position`.
    pub fn commit_reserved_position(
        &mut self,
        reservation: ProductPositionReservation,
        id: ProductStateId,
        state: S,
        reconstruction: R,
    ) {
        assert_eq!(reservation.owner, self.graph.owner);
        self.graph.insert_product_at(
            id,
            state,
            reconstruction,
            reservation.depth,
            reservation.root,
        );
        self.pending_outgoing.push(0);
    }

    /// Commit an edge occurrence after its target's C2 identity is settled.
    /// The source's edge storage must already have been reserved.
    pub fn commit_reserved_edge(
        &mut self,
        reservation: ProductEdgeReservation,
        target: ProductStateId,
        transition: T,
    ) {
        assert_eq!(reservation.owner, self.graph.owner);
        let index = self
            .graph
            .index_of(reservation.source)
            .expect("reserved edge source remains retained");
        self.pending_outgoing[index] = self.pending_outgoing[index]
            .checked_sub(1)
            .expect("reserved edge remains pending until commit or cancel");
        self.pending_edges = self
            .pending_edges
            .checked_sub(1)
            .expect("reserved edge remains pending until commit or cancel");
        self.graph
            .push_edge_reserved(reservation.source, target, transition);
    }

    /// Cancel an edge reservation when the associated C2 transaction fails.
    pub fn cancel_reserved_edge(&mut self, reservation: ProductEdgeReservation) {
        assert_eq!(reservation.owner, self.graph.owner);
        let index = self
            .graph
            .index_of(reservation.source)
            .expect("reserved edge source remains retained");
        self.pending_outgoing[index] = self.pending_outgoing[index]
            .checked_sub(1)
            .expect("reserved edge remains pending until commit or cancel");
        self.pending_edges = self
            .pending_edges
            .checked_sub(1)
            .expect("reserved edge remains pending until commit or cancel");
    }

    /// Commit a root occurrence after its target's C2 identity is settled.
    /// The root occurrence capacity must already have been reserved.
    pub fn commit_reserved_root_occurrence(
        &mut self,
        source: RootOrdinal,
        target: ProductStateId,
        transition: T,
    ) {
        self.root_occurrences.push(ProductRootOccurrence {
            source,
            target,
            transition,
        });
    }

    /// Reserve one ordered edge occurrence before C2 admission. The target is
    /// supplied only after discovery returns Existing or New.
    pub fn prepare_edge(
        &mut self,
        source: ProductStateId,
        transition: T,
    ) -> Result<PreparedProductPublication<'_, S, T, F, R>, StoreError> {
        let index = self.open_source_index(source)?;
        self.reserve_edge_storage(index)?;
        Ok(PreparedProductPublication {
            graph: self,
            position: None,
            edge: Some(StagedProductEdge { source, transition }),
            root_occurrence: None,
        })
    }

    /// Stage a root transition that coalesces with an existing C2 position.
    pub fn prepare_existing_root_transition(
        &mut self,
        source: RootOrdinal,
        transition: T,
    ) -> Result<PreparedProductPublication<'_, S, T, F, R>, StoreError> {
        self.root_occurrences
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<ProductRootOccurrence<T>>()))?;
        Ok(PreparedProductPublication {
            graph: self,
            position: None,
            edge: None,
            root_occurrence: Some((source, transition)),
        })
    }

    /// Reserve space for one occurrence from a parent whose range is still open.
    pub fn reserve_outgoing(
        &mut self,
        source: ProductStateId,
    ) -> Result<ProductEdgeReservation, StoreError> {
        let index = self.open_source_index(source)?;
        let pending_edges = self
            .pending_edges
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        let source_pending = self.pending_outgoing[index]
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        self.reserve_edge_storage(index)?;
        self.pending_outgoing[index] = source_pending;
        self.pending_edges = pending_edges;
        Ok(ProductEdgeReservation {
            owner: self.graph.owner,
            source,
        })
    }

    /// Seal this C5 graph range after product expansion completes.
    ///
    /// The caller must return a complete parent from `OrderedProducer` so the
    /// shared C2 runner can close the same parent in its FIFO immediately
    /// afterward. This method does not complete or mutate C2.
    #[implements("FR-1097-AC-3", "FR-1097-AC-11")]
    pub fn close_discovered_position(
        &mut self,
        id: ProductStateId,
        findings: Vec<F>,
    ) -> Result<(), StoreError> {
        let index = self.open_source_index(id)?;
        if self.pending_outgoing[index] != 0 {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        self.graph.states[index].findings = findings;
        self.graph.states[index].expanded = true;
        Ok(())
    }

    fn open_source_index(&self, id: ProductStateId) -> Result<usize, StoreError> {
        let index = self
            .graph
            .index_of(id)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        if self.graph.states[index].expanded {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        Ok(index)
    }
}

impl<S, T, F, R> OrderedEdges<T> for ProductGraph<S, T, F, R> {
    #[implements("FR-1097-AC-8", "FR-1097-AC-11")]
    fn append_edge(
        &mut self,
        source: ProductStateId,
        target: ProductStateId,
        edge: T,
    ) -> Result<(), StoreError> {
        self.graph
            .index_of(target)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        let reservation = self.reserve_outgoing(source)?;
        self.commit_reserved_edge(reservation, target, edge);
        Ok(())
    }

    fn visit_outgoing(
        &self,
        source: ProductStateId,
        mut visit: impl FnMut(ProductStateId, &T) -> Result<(), StoreError>,
    ) -> Result<(), StoreError> {
        for edge in self.outgoing(source)? {
            let label = self
                .graph
                .transition(edge)
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            visit(edge.target, label)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::hash::{Hash, Hasher};

    use fsl_eval_kernel::model_check::ordered_frontier::DiscoveryFrontier;
    use fsl_eval_kernel::model_rows::{ModelRowArena, ModelRowId};
    use fsl_eval_kernel::row_view::{RowRef, RowSchema};
    use ix_trace_rs::trace;

    use super::*;
    use crate::model_check::product::{ProductState, RowProductIdentity};
    use crate::model_check::runtime_contract::{CheckedStepDiscovery, Insertion};
    use crate::model_check::store::{ExactKeyAccessError, ExactKeyFingerprint, ExactKeyView};

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-9", "FR-1097-AC-11")]
    fn materialized_product_commit_keeps_first_predecessor_and_every_ordered_edge() {
        use crate::model_check::graph::materialized_steps;
        use crate::model_check::store::TypedRootDiscovery;

        let mut store = ExactStateStore::<Vec<u8>>::new(2);
        store.start_queue(None);
        let graph = Rc::new(RefCell::new(ProductGraph::<u8, u8, (), ()>::for_discovery(&store)));
        let ordinal = store.begin_root_batch().unwrap();
        let TypedRootDiscovery::New(root, _, _) = store
            .discover_root_branch_prepared_by_fingerprint(
                ordinal,
                9,
                |_| Ok::<_, StoreError>(false),
                |_| unreachable!("the first root is new"),
                |_, source| Ok(SharedProductPublication::root(Rc::clone(&graph), source, 0, Some((0, ())))?),
                || Ok(()),
            ).unwrap()
        else {
            panic!("root was not published");
        };
        let successors = [(7, 1), (8, 1)];
        let mut steps = materialized_steps(&store, root, &successors).unwrap();
        let first = steps.next().unwrap();
        let second = steps.next().unwrap();
        let failed = publish_materialized_branch(
            &mut store, &graph, &first, 9, *first.transition(), None,
            |state| Ok::<_, StoreError>(state.state == Some(1)),
            |child| Ok((*child, ())),
            || Err(StoreError::new(StoreErrorCode::Write).into()),
        );
        assert!(matches!(failed, Err(ExactStoreError::Store(error)) if error.code == StoreErrorCode::Write));
        assert_eq!(store.queued_at(1).unwrap(), None);
        let TypedDiscovery::New(target, _) = publish_materialized_branch(
            &mut store, &graph, &first, 9, *first.transition(), None,
            |state| Ok::<_, StoreError>(state.state == Some(1)),
            |child| Ok((*child, ())),
            || Ok(()),
        ).unwrap() else {
            panic!("retry must publish the target");
        };
        let hit = publish_materialized_branch(
            &mut store, &graph, &second, 9, *second.transition(), None,
            |state| Ok::<_, StoreError>(state.state == Some(1)),
            |_| unreachable!("an exact hit at capacity cannot prepare a new state"),
            || Ok(()),
        ).unwrap();
        assert!(matches!(hit, TypedDiscovery::Existing(id) if id == target));
        graph.borrow_mut().close_discovered_position(root, Vec::new()).unwrap();
        store.finish_parent(root).unwrap();
        let mut edges = Vec::new();
        graph.borrow().visit_outgoing(root, |to, edge| {
            edges.push((to, *edge));
            Ok(())
        }).unwrap();
        assert_eq!(edges, [(target, 7), (target, 8)]);
        let first = store.retained_predecessor(target).unwrap().unwrap();
        assert_eq!(first.parent, root);
        assert_eq!(first.occurrence, 0);
    }

    #[derive(Clone, Copy, Eq, PartialEq)]
    struct Obligation(u8);

    impl Hash for Obligation {
        fn hash<H: Hasher>(&self, state: &mut H) {
            0_u8.hash(state);
        }
    }

    struct IndexMetadata(u64);

    impl ExactKeyFingerprint for IndexMetadata {
        fn exact_key_fingerprint(&self) -> u64 {
            self.0
        }
    }

    impl ExactKeyView for IndexMetadata {
        fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
        where
            V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
        {
            visitor(b"root")
        }

        fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
            Ok(4)
        }
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    fn prepared_product_position_drops_without_publishing_on_admission_error() {
        let mut store = ExactStateStore::<IndexMetadata>::new(1);
        store.start_queue(None);
        let mut graph = ProductGraph::<(), u8, (), ()>::for_discovery(&store);
        let prepared = graph
            .prepare_discovered_position(None, (), ())
            .expect("reserve pending graph payload");
        assert!(store
            .discover_root_bytes(b"root", || { Err(StoreError::new(StoreErrorCode::Bound)) })
            .is_err());
        drop(prepared);

        let Insertion::New(id) = store
            .discover_root_bytes(b"root", || {
                Ok(IndexMetadata(ExactKeyFingerprint::exact_key_fingerprint(
                    b"root",
                )))
            })
            .expect("retry root admission")
        else {
            panic!("the root is new after the failed callback");
        };
        assert!(graph.state(id).is_none());
        graph
            .prepare_discovered_position(None, (), ())
            .expect("reserve graph payload after retry")
            .commit(id);
        assert!(graph.state(id).is_some());
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    fn root_transition_occurrences_preserve_order_and_coalesced_targets() {
        let mut store = ExactStateStore::<IndexMetadata>::new(1);
        store.start_queue(None);
        let mut graph = ProductGraph::<u8, u8, (), ()>::for_discovery(&store);
        let source = RootOrdinal(17);

        let abandoned = graph
            .prepare_discovered_position(None, 9, ())
            .expect("reserve root branch")
            .with_root_transition(source, 10)
            .expect("reserve root occurrence");
        drop(abandoned);
        assert!(graph.root_occurrences().is_empty());

        let key = b"same product";
        let Insertion::New(target) = store
            .discover_root_bytes(key, || {
                Ok(IndexMetadata(ExactKeyFingerprint::exact_key_fingerprint(
                    key,
                )))
            })
            .expect("admit root product")
        else {
            panic!("first root branch is new");
        };
        graph
            .prepare_discovered_position(None, 9, ())
            .expect("reserve new root payload")
            .with_root_transition(source, 10)
            .expect("reserve new root occurrence")
            .commit(target);

        let Insertion::Existing(existing) = store
            .discover_root_bytes(key, || -> Result<IndexMetadata, StoreError> {
                panic!("existing root branch does not retain another C2 position")
            })
            .expect("find the coalesced root product")
        else {
            panic!("second root branch coalesces");
        };
        assert_eq!(existing, target);
        graph
            .prepare_existing_root_transition(source, 11)
            .expect("reserve existing root occurrence")
            .commit(existing);

        let occurrences = graph.root_occurrences();
        assert_eq!(occurrences.len(), 2);
        assert_eq!(occurrences[0].source, source);
        assert_eq!(occurrences[1].source, source);
        assert_eq!(occurrences[0].target, target);
        assert_eq!(occurrences[1].target, target);
        assert_eq!(occurrences[0].transition, 10);
        assert_eq!(occurrences[1].transition, 11);
    }

    #[test]
    #[trace("FR-1097-AC-3", "FR-1097-AC-11")]
    fn prepared_product_position_and_edge_drop_together_on_step_failure() {
        let mut store = ExactStateStore::<IndexMetadata>::new(2);
        store.start_queue(None);
        let mut graph = ProductGraph::<(), u8, (), ()>::for_discovery(&store);
        let root_guard = graph
            .prepare_discovered_position(None, (), ())
            .expect("reserve root payload");
        let Insertion::New(root) = store
            .discover_root_bytes(b"root", || {
                Ok(IndexMetadata(ExactKeyFingerprint::exact_key_fingerprint(
                    b"root",
                )))
            })
            .expect("admit root")
        else {
            panic!("the root is new");
        };
        root_guard.commit(root);

        let failed_guard = graph
            .prepare_discovered_position(Some(root), (), ())
            .expect("reserve candidate state")
            .with_edge(root, 7)
            .expect("reserve candidate edge");
        assert!(store
            .discover_successor_by(
                root,
                None,
                b"child",
                || -> Result<(IndexMetadata, ()), StoreError> {
                    Err(StoreError::new(StoreErrorCode::Bound))
                },
            )
            .is_err());
        drop(failed_guard);

        let CheckedStepDiscovery::New(child, ()) = store
            .discover_successor_by(root, None, b"child", || {
                Ok((
                    IndexMetadata(ExactKeyFingerprint::exact_key_fingerprint(b"child")),
                    (),
                ))
            })
            .expect("retry child admission")
        else {
            panic!("the failed candidate was not retained");
        };
        assert!(graph.state(child).is_none());
        assert_eq!(graph.graph.edge_count(), 0);
        let guard = graph
            .prepare_discovered_position(Some(root), (), ())
            .expect("reserve retry state")
            .with_edge(root, 8)
            .expect("reserve retry edge");
        guard.commit(child);
        assert!(graph.state(child).is_some());
        assert_eq!(graph.graph.edge_count(), 1);
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    fn reserved_product_positions_keep_ids_first_parent_and_hit_edge_order() {
        let mut store = ExactStateStore::<Vec<u8>>::new(3);
        store.start_queue(None);
        let mut graph = ProductGraph::<u8, u8, (), ()>::for_discovery(&store);

        let first_parent_reservation = graph.reserve_position(None).unwrap();
        graph.reserve_root_occurrence().unwrap();
        let Insertion::New(first_parent) = store
            .discover_root_bytes(b"first-parent", || Ok(b"first-parent".to_vec()))
            .unwrap()
        else {
            panic!("the first parent is new");
        };
        let root_ordinal = store
            .with_predecessor(first_parent, |predecessor| predecessor.root_ordinal())
            .unwrap()
            .expect("C2 assigns the admitted root its ordinal");
        assert_eq!(first_parent_reservation.depth, 0);
        graph.commit_reserved_position(first_parent_reservation, first_parent, 1, ());
        graph.commit_reserved_root_occurrence(root_ordinal, first_parent, 41);

        let second_parent_reservation = graph.reserve_position(None).unwrap();
        let Insertion::New(second_parent) = store
            .discover_root_bytes(b"second-parent", || Ok(b"second-parent".to_vec()))
            .unwrap()
        else {
            panic!("the second parent is new");
        };
        graph.commit_reserved_position(second_parent_reservation, second_parent, 2, ());

        let child_reservation = graph.reserve_position(Some(first_parent)).unwrap();
        let first_edge = graph.reserve_outgoing(first_parent).unwrap();
        let CheckedStepDiscovery::New(child, ()) = store
            .discover_successor_by(first_parent, None, b"shared-child", || {
                Ok((b"shared-child".to_vec(), ()))
            })
            .unwrap()
        else {
            panic!("the child is new under its first parent");
        };
        graph.commit_reserved_position(child_reservation, child, 3, ());
        graph.commit_reserved_edge(first_edge, child, 21);

        let repeated_edge = graph.reserve_outgoing(first_parent).unwrap();
        let CheckedStepDiscovery::Existing(hit) = store
            .discover_successor_by(
                first_parent,
                None,
                b"shared-child",
                || -> Result<(Vec<u8>, ()), StoreError> {
                    panic!("a C2 hit must not reserve another product position")
                },
            )
            .unwrap()
        else {
            panic!("the second parent reaches the existing product");
        };
        assert_eq!(hit, child);
        graph.commit_reserved_edge(repeated_edge, hit, 22);

        let second_parent_edge = graph.reserve_outgoing(second_parent).unwrap();
        let CheckedStepDiscovery::Existing(hit_from_second_parent) = store
            .discover_successor_by(
                second_parent,
                None,
                b"shared-child",
                || -> Result<(Vec<u8>, ()), StoreError> {
                    panic!("a C2 hit must not reserve another product position")
                },
            )
            .unwrap()
        else {
            panic!("the second parent reaches the existing product");
        };
        assert_eq!(hit_from_second_parent, child);
        graph.commit_reserved_edge(second_parent_edge, hit_from_second_parent, 23);

        assert_eq!(graph.root_occurrences().len(), 1);
        assert_eq!(graph.root_occurrences()[0].source, root_ordinal);
        assert_eq!(graph.root_occurrences()[0].target, first_parent);
        assert_eq!(graph.root_occurrences()[0].transition, 41);
        assert_eq!(graph.state(child).unwrap().depth, 1);

        let pending = graph.reserve_outgoing(first_parent).unwrap();
        assert_eq!(
            graph.close_discovered_position(first_parent, Vec::new()),
            Err(StoreError::new(StoreErrorCode::KeyMismatch))
        );
        graph.cancel_reserved_edge(pending);
        graph
            .close_discovered_position(first_parent, Vec::new())
            .unwrap();
        store.finish_parent(first_parent).unwrap();
        store.finish_parent(second_parent).unwrap();
        graph
            .close_discovered_position(second_parent, Vec::new())
            .unwrap();
        let mut first_parent_edges = Vec::new();
        graph
            .visit_outgoing(first_parent, |target, edge| {
                first_parent_edges.push((target, *edge));
                Ok(())
            })
            .unwrap();
        assert_eq!(first_parent_edges, [(child, 21), (child, 22)]);
        let mut second_parent_edges = Vec::new();
        graph
            .visit_outgoing(second_parent, |target, edge| {
                second_parent_edges.push((target, *edge));
                Ok(())
            })
            .unwrap();
        assert_eq!(second_parent_edges, [(child, 23)]);
        assert_eq!(
            store
                .with_predecessor(child, |first| first.parent())
                .unwrap(),
            Some(first_parent)
        );
    }

    #[test]
    #[trace("FR-1097-AC-3", "FR-1097-AC-11")]
    fn concurrent_edge_reservations_cover_every_pending_append() {
        let mut store = ExactStateStore::<Vec<u8>>::new(1);
        store.start_queue(None);
        let mut graph = ProductGraph::<(), u8, (), ()>::for_discovery(&store);
        let reservation = graph.reserve_position(None).unwrap();
        let Insertion::New(root) = store
            .discover_root_bytes(b"root", || Ok(b"root".to_vec()))
            .unwrap()
        else {
            panic!("the root is new");
        };
        graph.commit_reserved_position(reservation, root, (), ());

        graph.graph.edges.shrink_to_fit();
        graph.graph.transitions.shrink_to_fit();
        graph.graph.outgoing[0].shrink_to_fit();
        let mut pending = Vec::new();
        for _ in 0..5 {
            pending.push(graph.reserve_outgoing(root).unwrap());
        }

        assert_eq!(graph.pending_edges, pending.len());
        let required = graph.graph.edge_count() + pending.len();
        assert!(graph.graph.edges.capacity() >= required);
        assert!(graph.graph.transitions.capacity() >= required);
        assert!(graph.graph.outgoing[0].capacity() >= pending.len());
        for reservation in pending {
            graph.cancel_reserved_edge(reservation);
        }
        assert_eq!(graph.pending_edges, 0);
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    #[trace("TC-3319", "FR-1097-AC-1", "FR-1097-AC-13")]
    fn qsl5113_c5_colliding_obligations_keep_distinct_ids_and_hit_edges() {
        let mut rows = ModelRowArena::try_new().unwrap();
        let schema = RowSchema::try_new(1, 8).unwrap();
        let view = RowRef::try_from_bytes(&[7], schema).unwrap();
        let row = rows.intern(view).unwrap();
        assert_eq!(rows.intern(view).unwrap(), row);
        let model = [row];
        let mut store = ExactStateStore::<IndexMetadata>::new(3);
        store.start_queue(None);
        let mut graph = ProductGraph::<_, u8, (), ()>::for_discovery(&store);
        let prepared_root = graph
            .prepare_discovered_position(
                None,
                ProductState {
                    model,
                    property: Obligation(0),
                },
                (),
            )
            .unwrap();
        let Insertion::New(root) = store
            .discover_root_bytes(b"root", || {
                Ok(IndexMetadata(ExactKeyFingerprint::exact_key_fingerprint(
                    b"root",
                )))
            })
            .unwrap()
        else {
            panic!("the initial position is new");
        };
        prepared_root.commit(root);

        let fingerprint = RowProductIdentity {
            model: &model,
            property: &Obligation(1),
        }
        .membership_fingerprint();
        let mut retained: Vec<(ProductStateId, ProductState<[ModelRowId; 1], Obligation>)> =
            Vec::new();
        let [first, second] =
            [(Obligation(1), 9), (Obligation(2), 10)].map(|(obligation, edge_label)| {
                let query = RowProductIdentity {
                    model: &model,
                    property: &obligation,
                };
                assert_eq!(query.membership_fingerprint(), fingerprint);
                assert_eq!(
                    query
                        .lookup(&store, |id| {
                            let state = graph
                                .payload(id)
                                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
                            Ok::<_, StoreError>(RowProductIdentity {
                                model: &state.model,
                                property: &state.property,
                            })
                        })
                        .unwrap(),
                    None
                );
                let prepared = graph
                    .prepare_discovered_position(
                        Some(root),
                        ProductState {
                            model,
                            property: obligation,
                        },
                        (),
                    )
                    .unwrap()
                    .with_edge(root, edge_label)
                    .unwrap();
                let CheckedStepDiscovery::New(id, ()) = store
                    .discover_synthetic_step_by(
                        root,
                        fingerprint,
                        |id| {
                            Ok::<_, StoreError>(retained.iter().any(|(known_id, state)| {
                                *known_id == id
                                    && state.model == model
                                    && state.property == obligation
                            }))
                        },
                        || Ok((IndexMetadata(fingerprint), ())),
                    )
                    .unwrap()
                else {
                    panic!("a distinct obligation is new");
                };
                prepared.commit(id);
                retained.push((
                    id,
                    ProductState {
                        model,
                        property: obligation,
                    },
                ));
                id
            });
        assert_ne!(first, second);

        let repeated_edge = graph.prepare_edge(root, 11).unwrap();
        let repeated = store
            .discover_synthetic_step_by(
                root,
                fingerprint,
                |id| {
                    Ok::<_, StoreError>(retained.iter().any(|(known_id, state)| {
                        *known_id == id && state.model == model && state.property == Obligation(1)
                    }))
                },
                || -> Result<(IndexMetadata, ()), StoreError> {
                    panic!("a hit at capacity must not retain again")
                },
            )
            .unwrap();
        let CheckedStepDiscovery::Existing(repeated_id) = repeated else {
            panic!("the repeated obligation is an existing position");
        };
        assert_eq!(repeated_id, first);
        repeated_edge.commit(repeated_id);
        let open = StoreError::new(StoreErrorCode::KeyMismatch);
        assert!(matches!(graph.outgoing(root), Err(error) if error == open));
        assert_eq!(
            graph.visit_outgoing(root, |_, _| panic!("an open range cannot lend edges")),
            Err(open)
        );
        assert!(store.finish_parent(first).is_err());
        store.finish_parent(root).unwrap();
        graph.close_discovered_position(root, Vec::new()).unwrap();
        assert!(graph.append_edge(root, first, 9).is_err());
        assert!(graph.close_discovered_position(root, Vec::new()).is_err());
        let mut retained = Vec::new();
        graph
            .visit_outgoing(root, |target, label| {
                retained.push((target, *label));
                Ok(())
            })
            .unwrap();
        assert_eq!(retained, [(first, 9), (second, 10), (first, 11)]);
        assert_eq!(
            store
                .with_predecessor(first, |first| first.parent())
                .unwrap(),
            Some(root)
        );
    }
}
