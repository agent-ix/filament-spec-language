// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact, discovery-ordered state retention for EN-1 consumers.

use std::borrow::Borrow;
use std::hash::Hash;

use fsl_eval_kernel::state_key_index::StateKeyIndex;
use ix_trace_rs::implements;

use super::runtime_contract::{
    next_store_owner, Insertion, Predecessor, PredecessorDetails, PredecessorRecord,
    PredecessorView, RootOrdinal, StateStore, StoreError, StoreErrorCode, StoreProductStateId,
};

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
    predecessors: Vec<PredecessorRecord>,
    predecessor_details: Vec<(usize, PredecessorDetails)>,
    index: StateKeyIndex,
    max_states: usize,
    owner: u64,
    next_root_ordinal: u64,
    relation: Option<fsl_eval::simulation::runtime_contract::BorrowedRelationKey>,
}

impl<K> ExactStateStore<K> {
    /// Create an empty store with a maximum number of distinct states.
    #[must_use]
    pub fn new(max_states: usize) -> Self {
        Self {
            keys: Vec::new(),
            predecessors: Vec::new(),
            predecessor_details: Vec::new(),
            index: StateKeyIndex::default(),
            max_states,
            owner: next_store_owner(),
            next_root_ordinal: 0,
            relation: None,
        }
    }

    /// Bind this new store to one prepared relation. An equal model prepared
    /// separately cannot publish step predecessors into this history.
    pub fn for_relation(
        max_states: usize,
        relation: fsl_eval::simulation::runtime_contract::BorrowedRelationKey,
    ) -> Self {
        let mut store = Self::new(max_states);
        store.relation = Some(relation);
        store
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

    /// Bytes held by the store's allocated arrays, excluding allocations
    /// owned by key payloads and allocator metadata.
    #[must_use]
    pub fn retained_capacity_bytes(&self) -> usize {
        self.keys
            .capacity()
            .saturating_mul(std::mem::size_of::<K>())
            .saturating_add(
                self.predecessors
                    .capacity()
                    .saturating_mul(std::mem::size_of::<PredecessorRecord>()),
            )
            .saturating_add(
                self.predecessor_details
                    .capacity()
                    .saturating_mul(std::mem::size_of::<(usize, PredecessorDetails)>()),
            )
            .saturating_add(self.index.resident_capacity_bytes())
    }

    /// Allocated bytes per retained state, including spare capacity.
    #[must_use]
    pub fn retained_capacity_bytes_per_state(&self) -> Option<usize> {
        (!self.keys.is_empty()).then(|| self.retained_capacity_bytes() / self.keys.len())
    }

    /// Inline predecessor bytes for each allocated position. Exceptional
    /// provenance and noncompact occurrences are measured in the sidecar.
    pub const fn predecessor_record_bytes(&self) -> usize {
        std::mem::size_of::<PredecessorRecord>()
    }

    /// Stable discovery position after checking that this store owns the ID.
    pub fn discovery_ordinal(&self, id: StoreProductStateId) -> Result<usize, StoreError> {
        self.validate_id(id)
    }

    /// Discover a successful checked model step. The borrowed parent must be
    /// the producer's actual parent loan and its key must match this store.
    /// The complete successor row is compared before retention runs.
    pub fn discover_step(
        &mut self,
        parent: StoreProductStateId,
        parent_row: fsl_eval_kernel::row_view::RowRef<'_>,
        step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
        build_key: impl FnOnce() -> Result<K, StoreError>,
    ) -> Result<Insertion, StoreError>
    where
        K: Borrow<[u8]> + Eq + Hash,
    {
        let index = self.validate_id(parent)?;
        let relation = self
            .relation
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        if self.keys[index].borrow() != parent_row.bytes()
            || !step.is_successor_of(
                relation,
                parent_row,
                fsl_eval::simulation::NativeParentOrdinal(index as u128),
            )
        {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        self.discover(step.post_state().bytes(), |store| {
            let key = build_key()?;
            let predecessor =
                store.step_predecessor(parent, step.occurrence(), step.choice(), None, None)?;
            Ok((key, predecessor))
        })
    }

    fn id(&self, index: usize) -> StoreProductStateId {
        StoreProductStateId::new(self.owner, index)
    }

    fn validate_id(&self, id: StoreProductStateId) -> Result<usize, StoreError> {
        if id.owner() != self.owner || id.index() >= self.keys.len() {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        Ok(id.index())
    }

    /// Discover a borrowed candidate, materializing its retained key only
    /// when exact membership says it is new.
    pub fn discover<Q>(
        &mut self,
        candidate: &Q,
        retain: impl FnOnce(&Self) -> Result<(K, Predecessor), StoreError>,
    ) -> Result<Insertion, StoreError>
    where
        K: Borrow<Q> + Eq + Hash,
        Q: Eq + Hash + ?Sized,
    {
        if let Some(index) = self.index.get(candidate, |index| &self.keys[index]) {
            return Ok(Insertion::Existing(self.id(index)));
        }
        if self.keys.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        self.keys
            .len()
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        let (key, predecessor) = retain(self)?;
        self.validate_predecessor(&predecessor)?;
        if matches!(predecessor.record(), PredecessorRecord::Root(_)) {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        if key.borrow() != candidate {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        self.insert_new(key, predecessor)
    }

    /// Discover a root in this store's canonical initial stream.
    pub fn discover_root<Q>(
        &mut self,
        candidate: &Q,
        build_key: impl FnOnce() -> Result<K, StoreError>,
    ) -> Result<Insertion, StoreError>
    where
        K: Borrow<Q> + Eq + Hash,
        Q: Eq + Hash + ?Sized,
    {
        let next_ordinal = self
            .next_root_ordinal
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        if let Some(index) = self.index.get(candidate, |index| &self.keys[index]) {
            self.next_root_ordinal = next_ordinal;
            return Ok(Insertion::Existing(self.id(index)));
        }
        if self.keys.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let key = build_key()?;
        if key.borrow() != candidate {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        let predecessor = self.root_predecessor();
        let insertion = self.insert_new(key, predecessor)?;
        self.next_root_ordinal = next_ordinal;
        Ok(insertion)
    }

    fn validate_predecessor(&self, predecessor: &Predecessor) -> Result<(), StoreError> {
        if predecessor.owner() != self.owner {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        if let PredecessorRecord::Root(ordinal) = predecessor.record() {
            if ordinal.0 != self.next_root_ordinal {
                return Err(StoreError::new(StoreErrorCode::UnknownId));
            }
            self.next_root_ordinal
                .checked_add(1)
                .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        }
        if let PredecessorRecord::Step { parent } | PredecessorRecord::GeneralStep { parent, .. } =
            predecessor.record()
        {
            if *parent >= self.keys.len() {
                return Err(StoreError::new(StoreErrorCode::UnknownId));
            }
        }
        Ok(())
    }

    fn advance_root(&mut self, record: &PredecessorRecord) {
        if matches!(record, PredecessorRecord::Root(_)) {
            self.next_root_ordinal = self
                .next_root_ordinal
                .checked_add(1)
                .expect("root ordinal is checked during predecessor validation");
        }
    }

    fn details_for(&self, index: usize) -> Option<&PredecessorDetails> {
        self.predecessor_details
            .binary_search_by_key(&index, |(held, _)| *held)
            .ok()
            .and_then(|position| self.predecessor_details.get(position))
            .map(|(_, details)| details)
    }

    /// Construct a root predecessor owned by this store.
    fn root_predecessor(&self) -> Predecessor {
        Predecessor {
            owner: self.owner,
            record: PredecessorRecord::Root(RootOrdinal(self.next_root_ordinal)),
            details: None,
        }
    }

    /// Construct a compact predecessor for a published parent in this store.
    ///
    /// Kept crate-private until QSL-5108 supplies checked action-occurrence,
    /// origin-custody, and permutation capabilities from the producer.
    pub(super) fn step_predecessor(
        &self,
        parent: StoreProductStateId,
        occurrence: fsl_eval::simulation::runtime_contract::ActionOccurrence,
        choice: fsl_eval::simulation::model::native_ir::NativeRank,
        origin_delta: Option<
            std::sync::Arc<fsl_eval::simulation::model::NativeCandidateOriginDelta>,
        >,
        permutation: Option<fsl_eval::simulation::Permutation>,
    ) -> Result<Predecessor, StoreError> {
        let parent = self.validate_id(parent)?;
        if matches!(
            choice,
            fsl_eval::simulation::model::native_ir::NativeRank::Absent
        ) && origin_delta.is_none()
            && permutation.is_none()
        {
            if let Some(occurrence) = occurrence.retain_general() {
                return Ok(Predecessor {
                    owner: self.owner,
                    record: PredecessorRecord::GeneralStep { parent, occurrence },
                    details: None,
                });
            }
        }
        Ok(Predecessor {
            owner: self.owner,
            record: PredecessorRecord::Step { parent },
            details: Some(PredecessorDetails {
                occurrence,
                choice,
                origin_delta,
                permutation,
            }),
        })
    }

    fn insert_new(&mut self, key: K, predecessor: Predecessor) -> Result<Insertion, StoreError>
    where
        K: Eq + Hash,
    {
        if self.keys.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let next_len = self
            .keys
            .len()
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        let id = self.id(self.keys.len());
        self.keys
            .try_reserve(1)
            .map_err(|_| StoreError::new(StoreErrorCode::Allocation))?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::new(StoreErrorCode::Allocation))?;
        if predecessor.details.is_some() {
            self.predecessor_details
                .try_reserve(1)
                .map_err(|_| StoreError::new(StoreErrorCode::Allocation))?;
        }
        let inserted = self
            .index
            .try_insert(&key, id.index(), |index| &self.keys[index])
            .map_err(|_| StoreError::new(StoreErrorCode::Allocation))?;
        if !inserted {
            let existing = self
                .index
                .get(&key, |index| &self.keys[index])
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            return Ok(Insertion::Existing(self.id(existing)));
        }
        self.keys.push(key);
        self.predecessors.push(predecessor.record);
        if let Some(details) = predecessor.details {
            self.predecessor_details.push((id.index(), details));
        }
        debug_assert_eq!(self.keys.len(), next_len);
        Ok(Insertion::New(id))
    }
}

#[implements("FR-1097-AC-8")]
impl<K: Eq + Hash> StateStore<K> for ExactStateStore<K> {
    fn lookup<Q>(&self, key: &Q) -> Result<Option<StoreProductStateId>, StoreError>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized,
    {
        Ok(self
            .index
            .get(key, |index| &self.keys[index])
            .map(|index| self.id(index)))
    }

    fn insert(&mut self, key: K, predecessor: Predecessor) -> Result<Insertion, StoreError> {
        self.validate_predecessor(&predecessor)?;
        if let Some(id) = self
            .index
            .get(&key, |index| &self.keys[index])
            .map(|index| self.id(index))
        {
            self.advance_root(predecessor.record());
            return Ok(Insertion::Existing(id));
        }
        let record = predecessor.record().clone();
        let insertion = self.insert_new(key, predecessor)?;
        self.advance_root(&record);
        Ok(insertion)
    }

    fn with_key<R>(
        &self,
        id: StoreProductStateId,
        visit: impl FnOnce(&K) -> R,
    ) -> Result<R, StoreError> {
        let index = self.validate_id(id)?;
        self.keys
            .get(index)
            .map(visit)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))
    }

    fn with_predecessor<R>(
        &self,
        id: StoreProductStateId,
        visit: impl FnOnce(&PredecessorView<'_>) -> R,
    ) -> Result<R, StoreError> {
        let index = self.validate_id(id)?;
        let record = self
            .predecessors
            .get(index)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        let details = self.details_for(index);
        Ok(visit(&PredecessorView {
            owner: self.owner,
            record,
            details,
        }))
    }

    fn visit(
        &self,
        mut visit: impl FnMut(StoreProductStateId, &K, &PredecessorView<'_>) -> Result<(), StoreError>,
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
            visit(
                self.id(index),
                key,
                &PredecessorView {
                    owner: self.owner,
                    record: predecessor,
                    details: self.details_for(index),
                },
            )?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-8")]
    fn borrowed_lookup_keeps_first_predecessor_and_discovery_order() {
        let mut store = ExactStateStore::new(2);
        let Insertion::New(alpha) = store
            .discover_root(&b"alpha"[..], || Ok(b"alpha".to_vec()))
            .unwrap()
        else {
            panic!()
        };
        let Insertion::New(beta) = store
            .discover_root(&b"beta"[..], || Ok(b"beta".to_vec()))
            .unwrap()
        else {
            panic!()
        };
        assert_eq!(store.lookup(&b"alpha"[..]).unwrap(), Some(alpha));
        assert_eq!(
            store
                .discover_root(&b"alpha"[..], || Ok(b"alpha".to_vec()))
                .unwrap(),
            Insertion::Existing(alpha)
        );
        assert_eq!(
            store
                .discover_root(&b"gamma"[..], || Ok(b"gamma".to_vec()))
                .unwrap_err()
                .code,
            StoreErrorCode::Bound
        );

        let mut visited = Vec::new();
        store
            .visit(|id, key, predecessor| {
                let Some(ordinal) = predecessor.root_ordinal() else {
                    return Err(StoreError::new(StoreErrorCode::UnknownId));
                };
                visited.push((id, key.clone(), ordinal.0));
                Ok(())
            })
            .unwrap();
        assert_eq!(
            visited,
            vec![(alpha, b"alpha".to_vec(), 0), (beta, b"beta".to_vec(), 1)]
        );
    }

    #[derive(Clone, Debug, Eq, PartialEq)]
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
        let Insertion::New(first_id) = store.discover_root(&first, || Ok(first.clone())).unwrap()
        else {
            panic!()
        };
        let Insertion::New(second_id) =
            store.discover_root(&second, || Ok(second.clone())).unwrap()
        else {
            panic!()
        };
        assert_eq!(store.lookup(&CollidingKey(1)).unwrap(), Some(first_id));
        assert_eq!(store.lookup(&CollidingKey(2)).unwrap(), Some(second_id));
        assert_eq!(store.lookup(&CollidingKey(3)).unwrap(), None);
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn handles_are_store_scoped_and_discover_builds_only_for_new_keys() {
        let mut left = ExactStateStore::<Vec<u8>>::new(4);
        let mut right = ExactStateStore::<Vec<u8>>::new(4);
        let Insertion::New(left_root) = left
            .discover_root(&b"root"[..], || Ok(b"root".to_vec()))
            .unwrap()
        else {
            panic!()
        };
        let Insertion::New(right_root) = right
            .discover_root(&b"root"[..], || Ok(b"root".to_vec()))
            .unwrap()
        else {
            panic!()
        };
        assert_ne!(left_root, right_root);
        assert_eq!(
            left.with_key(right_root, |_| ()).unwrap_err().code,
            StoreErrorCode::UnknownId
        );

        let mut built = false;
        assert_eq!(
            left.discover(&b"root"[..], |_| {
                built = true;
                Err(StoreError::new(StoreErrorCode::Bound))
            })
            .unwrap(),
            Insertion::Existing(left_root)
        );
        assert!(!built);
        assert_eq!(
            left.discover(&b"probe"[..], |store| {
                let predecessor = store.step_predecessor(
                    left_root,
                    fsl_eval::simulation::runtime_contract::ActionOccurrence::store_fixture(
                        fsl_eval::simulation::model::native_ir::NativeRowOrdinal(1),
                    ),
                    fsl_eval::simulation::model::native_ir::NativeRank::Absent,
                    None,
                    None,
                )?;
                Ok((b"root".to_vec(), predecessor))
            })
            .unwrap_err()
            .code,
            StoreErrorCode::KeyMismatch
        );
        let Insertion::New(child) = left
            .discover(&b"child"[..], |store| {
                let predecessor = store.step_predecessor(
                    left_root,
                    fsl_eval::simulation::runtime_contract::ActionOccurrence::store_fixture(
                        fsl_eval::simulation::model::native_ir::NativeRowOrdinal(0),
                    ),
                    fsl_eval::simulation::model::native_ir::NativeRank::Absent,
                    None,
                    None,
                )?;
                Ok((b"child".to_vec(), predecessor))
            })
            .unwrap()
        else {
            panic!()
        };
        assert_eq!(left.len(), 2);
        assert!(left
            .with_predecessor(child, |predecessor| predecessor
                .step()
                .is_some_and(|step| step.parent == left_root))
            .unwrap());
        assert_eq!(
            left.discover(&b"bad"[..], |_| Ok((
                b"bad".to_vec(),
                right.root_predecessor()
            )))
            .unwrap_err()
            .code,
            StoreErrorCode::UnknownId
        );
    }

    #[test]
    #[ignore = "explicit QSL-5117 retained-store measurement"]
    fn report_exact_store_residency_at_checkpoint_sizes() {
        fn proc_kib(field: &str) -> Option<usize> {
            std::fs::read_to_string("/proc/self/status")
                .ok()?
                .lines()
                .find_map(|line| {
                    let (name, rest) = line.split_once(':')?;
                    (name == field)
                        .then(|| rest.split_whitespace().next()?.parse().ok())
                        .flatten()
                })
        }

        let mut store = ExactStateStore::<[u8; 16]>::new(524_289);
        let mut previous_rss: Option<(u64, usize)> = proc_kib("VmRSS").map(|rss| (0, rss));
        eprintln!(
            "index_entry_bytes={} index_slot_entry_bytes={}",
            StateKeyIndex::<std::collections::hash_map::RandomState>::index_entry_size_bytes(),
            StateKeyIndex::<std::collections::hash_map::RandomState>::slot_entry_size_bytes(),
        );
        for index in 0_u64..524_289 {
            let mut key = [0_u8; 16];
            key[..8].copy_from_slice(&index.to_le_bytes());
            let insertion = if index == 0 {
                store.discover_root(&key, || Ok(key)).unwrap()
            } else {
                let parent = store.id(usize::try_from(index - 1).unwrap());
                store
                    .discover(&key, |store| {
                        let predecessor = store.step_predecessor(
                            parent,
                            fsl_eval::simulation::runtime_contract::ActionOccurrence::store_fixture(
                                fsl_eval::simulation::model::native_ir::NativeRowOrdinal(
                                    u128::from(index),
                                ),
                            ),
                            fsl_eval::simulation::model::native_ir::NativeRank::Present(
                                u128::from(index),
                            ),
                            None,
                            None,
                        )?;
                        Ok((key, predecessor))
                    })
                    .unwrap()
            };
            assert!(matches!(insertion, Insertion::New(_)));
            let count = index + 1;
            if matches!(count, 32_768 | 65_536 | 100_000 | 524_288 | 524_289) {
                let rss_kib = proc_kib("VmRSS");
                let marginal_rss_bytes_per_state = rss_kib
                    .zip(previous_rss)
                    .filter(|(_, (previous_count, _))| count > *previous_count)
                    .map(|(rss, (previous_count, previous_rss))| {
                        (rss.saturating_sub(previous_rss)).saturating_mul(1024)
                            / usize::try_from(count - previous_count).unwrap_or(usize::MAX)
                    });
                eprintln!(
                    "states={count} retained_capacity_bytes={} retained_capacity_bytes_per_state={} vm_rss_kib={rss_kib:?} vm_hwm_kib={:?} marginal_rss_bytes_per_new_state={marginal_rss_bytes_per_state:?} index_capacity={}",
                    store.retained_capacity_bytes(),
                    store.retained_capacity_bytes_per_state().unwrap(),
                    proc_kib("VmHWM"),
                    store.index.capacity(),
                );
                if let Some(rss_kib) = rss_kib {
                    previous_rss = Some((count, rss_kib));
                }
            }
        }
    }
}
