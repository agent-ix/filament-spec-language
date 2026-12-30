// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact, discovery-ordered state retention for EN-1 consumers.

use std::borrow::Borrow;
use std::hash::Hash;

use fsl_eval_kernel::state_key_index::StateKeyIndex;
use ix_trace_rs::implements;

use super::graph::ProductStateId;
use super::runtime_contract::{Insertion, Predecessor, StateStore, StoreError, StoreErrorCode};

/// In-memory exact state store with stable discovery-order identifiers.
///
/// Keys and first predecessors are retained once in parallel compact arrays.
/// The index stores only hashes and handles; exact borrowed key equality
/// resolves every collision. The configured maximum is a physical state
/// capacity bound. No state or predecessor is published until all required
/// storage growth has succeeded.
#[derive(Debug)]
pub struct ExactStateStore<K> {
    keys: Vec<K>,
    predecessors: Vec<Predecessor>,
    index: StateKeyIndex,
    max_states: usize,
}

impl<K> ExactStateStore<K> {
    /// Create an empty store with a maximum number of distinct states.
    #[must_use]
    pub fn new(max_states: usize) -> Self {
        Self {
            keys: Vec::new(),
            predecessors: Vec::new(),
            index: StateKeyIndex::default(),
            max_states,
        }
    }

    /// Number of states in discovery order.
    #[must_use]
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    /// Whether the store contains no states.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    /// Maximum number of distinct states accepted by this store.
    #[must_use]
    pub const fn max_states(&self) -> usize {
        self.max_states
    }
}

#[implements("FR-1097-AC-8")]
impl<K: Eq + Hash> StateStore<K> for ExactStateStore<K> {
    fn lookup<Q>(&self, key: &Q) -> Result<Option<ProductStateId>, StoreError>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        Ok(self
            .index
            .get(key, |index| &self.keys[index])
            .map(ProductStateId::from_index))
    }

    fn insert(&mut self, key: K, predecessor: Predecessor) -> Result<Insertion, StoreError> {
        if let Some(id) = self
            .index
            .get(&key, |index| &self.keys[index])
            .map(ProductStateId::from_index)
        {
            return Ok(Insertion::Existing(id));
        }
        if self.keys.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let next_len = self
            .keys
            .len()
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        let id = ProductStateId::from_index(self.keys.len());

        self.keys
            .try_reserve(1)
            .map_err(|_| StoreError::new(StoreErrorCode::Allocation))?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::new(StoreErrorCode::Allocation))?;
        self.index
            .try_insert(&key, id.index(), |index| &self.keys[index])
            .map_err(|_| StoreError::new(StoreErrorCode::Allocation))?;

        self.keys.push(key);
        self.predecessors.push(predecessor);
        debug_assert_eq!(self.keys.len(), next_len);
        debug_assert_eq!(self.keys.len(), self.predecessors.len());
        Ok(Insertion::New(id))
    }

    fn with_key<R>(
        &self,
        id: ProductStateId,
        visit: impl FnOnce(&K) -> R,
    ) -> Result<R, StoreError> {
        self.keys
            .get(id.index())
            .map(visit)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))
    }

    fn with_predecessor<R>(
        &self,
        id: ProductStateId,
        visit: impl FnOnce(&Predecessor) -> R,
    ) -> Result<R, StoreError> {
        self.predecessors
            .get(id.index())
            .map(visit)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))
    }

    fn visit(
        &self,
        mut visit: impl FnMut(ProductStateId, &K, &Predecessor) -> Result<(), StoreError>,
    ) -> Result<(), StoreError> {
        for index in 0..self.keys.len() {
            let key = self
                .keys
                .get(index)
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            let predecessor = self
                .predecessors
                .get(index)
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            visit(ProductStateId::from_index(index), key, predecessor)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn root(ordinal: u64) -> Predecessor {
        Predecessor::Root(super::super::runtime_contract::RootOrdinal(ordinal))
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn borrowed_lookup_keeps_first_predecessor_and_discovery_order() {
        let mut store = ExactStateStore::new(2);
        assert_eq!(
            store.insert(b"alpha".to_vec(), root(4)).unwrap(),
            Insertion::New(ProductStateId(0))
        );
        assert_eq!(
            store.insert(b"beta".to_vec(), root(5)).unwrap(),
            Insertion::New(ProductStateId(1))
        );
        assert_eq!(
            store.lookup(&b"alpha"[..]).unwrap(),
            Some(ProductStateId(0))
        );
        assert_eq!(
            store.insert(b"alpha".to_vec(), root(9)).unwrap(),
            Insertion::Existing(ProductStateId(0))
        );
        assert_eq!(
            store.insert(b"gamma".to_vec(), root(10)).unwrap_err().code,
            StoreErrorCode::Bound
        );

        let mut visited = Vec::new();
        store
            .visit(|id, key, predecessor| {
                let Predecessor::Root(ordinal) = predecessor else {
                    return Err(StoreError::new(StoreErrorCode::UnknownId));
                };
                visited.push((id, key.clone(), ordinal.0));
                Ok(())
            })
            .unwrap();
        assert_eq!(
            visited,
            vec![
                (ProductStateId(0), b"alpha".to_vec(), 4),
                (ProductStateId(1), b"beta".to_vec(), 5)
            ]
        );
    }

    #[derive(Debug, Eq, PartialEq)]
    struct CollidingKey(u8);

    impl Hash for CollidingKey {
        fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
            0_u8.hash(state);
        }
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn equal_hashes_do_not_merge_distinct_keys() {
        let mut store = ExactStateStore::new(3);
        let first = CollidingKey(1);
        let second = CollidingKey(2);
        assert_eq!(
            store.insert(first, root(0)).unwrap(),
            Insertion::New(ProductStateId(0))
        );
        assert_eq!(
            store.insert(second, root(1)).unwrap(),
            Insertion::New(ProductStateId(1))
        );
        assert_eq!(
            store.lookup(&CollidingKey(1)).unwrap(),
            Some(ProductStateId(0))
        );
        assert_eq!(
            store.lookup(&CollidingKey(2)).unwrap(),
            Some(ProductStateId(1))
        );
        assert_eq!(store.lookup(&CollidingKey(3)).unwrap(), None);
    }
}
