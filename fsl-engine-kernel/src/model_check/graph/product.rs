// SPDX-License-Identifier: AGPL-3.0-or-later
//! The payload and multiedges of C2-issued product positions.

use std::mem::size_of;
use std::ops::Deref;

use ix_trace_rs::implements;

use super::{ProductStateId, RetainedEdge, RetainedGraph, RetainedState};
use crate::model_check::runtime_contract::{OrderedEdges, StoreError, StoreErrorCode};
use crate::model_check::store::{ExactKeyBackend, ExactStateStore};

/// Retained graph payloads over positions issued by C2. Mutation is limited
/// to attaching admitted positions, appending ordered edges and closing parents.
pub struct ProductGraph<S, T, F, R> {
    graph: RetainedGraph<S, T, F, R>,
}

impl<S, T, F, R> Deref for ProductGraph<S, T, F, R> {
    type Target = RetainedGraph<S, T, F, R>;

    fn deref(&self) -> &Self::Target {
        &self.graph
    }
}

impl<S, T, F, R> ProductGraph<S, T, F, R> {
    /// Bind graph payloads and edges to the existing C2 discovery owner.
    pub fn for_discovery<K, B: ExactKeyBackend<K>>(store: &ExactStateStore<K, B>) -> Self {
        Self {
            graph: RetainedGraph::empty(store.owner()),
        }
    }

    /// Reserve payload storage for one C2 miss, before it becomes visible.
    pub fn reserve_discovered_position(&mut self, root: bool) -> Result<(), StoreError> {
        self.graph
            .states
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<RetainedState<S, F, R>>()))?;
        self.graph
            .outgoing
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<Vec<usize>>()))?;
        if root {
            self.graph
                .initial
                .try_reserve(1)
                .map_err(|_| StoreError::allocation(size_of::<ProductStateId>()))?;
        }
        Ok(())
    }

    /// Attach the reserved payload to the next ID issued by C2. The first
    /// predecessor determines the retained position's depth and whether it is a root.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11")]
    pub fn record_discovered_position<K, B: ExactKeyBackend<K>>(
        &mut self,
        store: &ExactStateStore<K, B>,
        id: ProductStateId,
        state: S,
        reconstruction: R,
    ) -> Result<(), StoreError> {
        let graph = &mut self.graph;
        if store.owner() != graph.owner || store.discovery_ordinal(id)? != graph.states.len() {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        let parent = store.with_predecessor(id, |predecessor| predecessor.parent())?;
        let depth = match parent {
            None => 0,
            Some(parent) => graph
                .state(parent)
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?
                .depth
                .checked_add(1)
                .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?,
        };
        if graph.states.len() == graph.states.capacity()
            || graph.outgoing.len() == graph.outgoing.capacity()
            || (parent.is_none() && graph.initial.len() == graph.initial.capacity())
        {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        graph.insert_at(id, state, reconstruction, depth);
        if parent.is_none() {
            graph.initial.push(id);
        }
        Ok(())
    }

    /// Reserve space for one occurrence from a parent whose range is still open.
    pub fn reserve_outgoing(&mut self, source: ProductStateId) -> Result<(), StoreError> {
        let index = self.open_source_index(source)?;
        self.graph
            .edges
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<RetainedEdge<T>>()))?;
        self.graph
            .transitions
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<T>()))?;
        self.graph.outgoing[index]
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(size_of::<usize>()))
    }

    /// Close a fully expanded parent after committing its last edge.
    #[implements("FR-1097-AC-11")]
    pub fn complete_discovered_position(
        &mut self,
        id: ProductStateId,
        findings: Vec<F>,
    ) -> Result<(), StoreError> {
        let index = self.open_source_index(id)?;
        self.graph.states[index].findings = findings;
        self.graph.states[index].expanded = true;
        Ok(())
    }

    fn open_source_index(&self, id: ProductStateId) -> Result<usize, StoreError> {
        let index = self
            .index_of(id)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        if self.states[index].expanded {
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
        self.index_of(target)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        self.reserve_outgoing(source)?;
        self.graph.push_edge(source, target, edge)
    }

    fn visit_outgoing(
        &self,
        source: ProductStateId,
        mut visit: impl FnMut(ProductStateId, &T) -> Result<(), StoreError>,
    ) -> Result<(), StoreError> {
        self.index_of(source)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        for edge in self.outgoing(source) {
            let label = self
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

    use fsl_eval_kernel::model_rows::ModelRowArena;
    use fsl_eval_kernel::row_view::{RowRef, RowSchema};
    use ix_trace_rs::trace;

    use super::*;
    use crate::model_check::product::{ProductState, RowProductIdentity};
    use crate::model_check::runtime_contract::{CheckedStepDiscovery, Insertion};
    use crate::model_check::store::{ExactKeyAccessError, ExactKeyFingerprint, ExactKeyView};

    #[derive(Eq, PartialEq)]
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
    fn qsl5113_c5_colliding_obligations_keep_distinct_ids_and_hit_edges() {
        let mut rows = ModelRowArena::try_new().unwrap();
        let schema = RowSchema::try_new(1, 8).unwrap();
        let view = RowRef::try_from_bytes(&[7], schema).unwrap();
        let row = rows.intern(view).unwrap();
        assert_eq!(rows.intern(view).unwrap(), row);
        let model = [row];
        let mut store = ExactStateStore::<IndexMetadata>::new(3);
        let mut graph = ProductGraph::<_, u8, (), ()>::for_discovery(&store);
        graph.reserve_discovered_position(true).unwrap();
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
        graph
            .record_discovered_position(
                &store,
                root,
                ProductState {
                    model,
                    property: Obligation(0),
                },
                (),
            )
            .unwrap();

        let fingerprint = RowProductIdentity {
            model: &model,
            property: &Obligation(1),
        }
        .membership_fingerprint();
        let [first, second] = [Obligation(1), Obligation(2)].map(|obligation| {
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
            graph.reserve_discovered_position(false).unwrap();
            let CheckedStepDiscovery::New(id, ()) = store
                .discover_synthetic_step_by(
                    root,
                    fingerprint,
                    |id| {
                        let state = graph
                            .payload(id)
                            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
                        Ok::<_, StoreError>(state.model == model && state.property == obligation)
                    },
                    || Ok((IndexMetadata(fingerprint), ())),
                )
                .unwrap()
            else {
                panic!("a distinct obligation is new");
            };
            graph
                .record_discovered_position(
                    &store,
                    id,
                    ProductState {
                        model,
                        property: obligation,
                    },
                    (),
                )
                .unwrap();
            graph.append_edge(root, id, 9).unwrap();
            id
        });
        assert_ne!(first, second);

        let repeated = store
            .discover_synthetic_step_by(
                root,
                fingerprint,
                |id| {
                    let state = graph
                        .payload(id)
                        .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
                    Ok::<_, StoreError>(state.model == model && state.property == Obligation(1))
                },
                || -> Result<(IndexMetadata, ()), StoreError> {
                    panic!("a hit at capacity must not retain again")
                },
            )
            .unwrap();
        assert!(matches!(repeated, CheckedStepDiscovery::Existing(id) if id == first));
        graph.append_edge(root, first, 9).unwrap();
        graph
            .complete_discovered_position(root, Vec::new())
            .unwrap();
        assert!(graph.append_edge(root, first, 9).is_err());
        assert!(graph
            .complete_discovered_position(root, Vec::new())
            .is_err());
        let mut retained = Vec::new();
        graph
            .visit_outgoing(root, |target, label| {
                retained.push((target, *label));
                Ok(())
            })
            .unwrap();
        assert_eq!(retained, [(first, 9), (second, 9), (first, 9)]);
        assert_eq!(
            store
                .with_predecessor(first, |first| first.parent())
                .unwrap(),
            Some(root)
        );
    }
}
