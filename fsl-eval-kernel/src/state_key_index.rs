// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared collision-safe indices for exact state identity.

use ix_trace_rs::implements;
use std::borrow::Borrow;
use std::collections::hash_map::RandomState;
#[cfg(any(test, feature = "test-support"))]
use std::hash::Hasher;
use std::hash::{BuildHasher, Hash};
use std::num::NonZeroU64;

/// A fallible growth failure for an exact state-key index.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("exact state-key index allocation failed")]
pub struct StateKeyIndexError;

/// An exact-key index storing stable external handles, never key copies.
///
/// Hashes select a probe sequence only. Every lookup compares the complete
/// borrowed key supplied by `key_at` before returning a handle. Callers own
/// keys and discovery order separately.
#[derive(Debug)]
pub struct StateKeyIndex<S = RandomState> {
    slots: Vec<Option<Entry>>,
    len: usize,
    hasher: S,
}

/// Byte callback hasher for explicit collision tests in test-support paths.
#[cfg(any(test, feature = "test-support"))]
#[derive(Debug)]
pub(crate) struct CallbackBuildHasher(fn(&[u8]) -> u64);

#[cfg(any(test, feature = "test-support"))]
pub(crate) struct CallbackHasher {
    hash: fn(&[u8]) -> u64,
    bytes: Vec<u8>,
}

#[cfg(any(test, feature = "test-support"))]
impl BuildHasher for CallbackBuildHasher {
    type Hasher = CallbackHasher;

    fn build_hasher(&self) -> Self::Hasher {
        CallbackHasher {
            hash: self.0,
            bytes: Vec::new(),
        }
    }
}

#[cfg(any(test, feature = "test-support"))]
impl Hasher for CallbackHasher {
    fn finish(&self) -> u64 {
        (self.hash)(&self.bytes)
    }

    fn write(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }
}

#[derive(Clone, Copy, Debug)]
struct Entry {
    hash: NonZeroU64,
    index: usize,
}

impl Entry {
    fn place(self, slots: &mut [Option<Self>]) {
        let mask = slots.len() - 1;
        let mut slot = self.hash.get() as usize & mask;
        while slots[slot].is_some() {
            slot = (slot + 1) & mask;
        }
        slots[slot] = Some(self);
    }
}

impl Default for StateKeyIndex<RandomState> {
    fn default() -> Self {
        Self::with_hasher(RandomState::new())
    }
}

#[implements("FR-1097-AC-8")]
impl<S: BuildHasher> StateKeyIndex<S> {
    /// Size of the occupied hash-and-handle entry, excluding its empty marker.
    #[must_use]
    pub const fn index_entry_size_bytes() -> usize {
        std::mem::size_of::<Entry>()
    }

    /// Size of one allocated optional slot, including its empty marker.
    #[must_use]
    pub const fn slot_entry_size_bytes() -> usize {
        std::mem::size_of::<Option<Entry>>()
    }

    /// Construct an empty exact-key index with the provided hasher.
    #[must_use]
    pub fn with_hasher(hasher: S) -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            hasher,
        }
    }

    /// Find the handle for a complete borrowed key.
    pub fn get<'a, Q, K>(&self, key: &Q, key_at: impl Fn(usize) -> &'a K) -> Option<usize>
    where
        K: Borrow<Q> + 'a + ?Sized,
        Q: Eq + Hash + ?Sized,
    {
        if self.slots.is_empty() {
            return None;
        }
        let hash = self.hash(key);
        let mask = self.slots.len() - 1;
        let mut slot = hash.get() as usize & mask;
        for _ in 0..self.slots.len() {
            let Some(entry) = self.slots[slot] else {
                return None;
            };
            if entry.hash == hash && key_at(entry.index).borrow() == key {
                return Some(entry.index);
            }
            slot = (slot + 1) & mask;
        }
        None
    }

    /// Find a handle using caller-owned comparison for a borrowed key.
    ///
    /// This supports compact arenas where a handle identifies a range rather
    /// than a directly borrowable key object. The comparator must check the
    /// complete identity; the stored hash is only a probe filter.
    pub fn get_by<Q: Hash + ?Sized>(
        &self,
        key: &Q,
        mut matches: impl FnMut(usize, &Q) -> bool,
    ) -> Option<usize> {
        if self.slots.is_empty() {
            return None;
        }
        let hash = self.hash(key);
        let mask = self.slots.len() - 1;
        let mut slot = hash.get() as usize & mask;
        for _ in 0..self.slots.len() {
            let Some(entry) = self.slots[slot] else {
                return None;
            };
            if entry.hash == hash && matches(entry.index, key) {
                return Some(entry.index);
            }
            slot = (slot + 1) & mask;
        }
        None
    }

    /// Test membership using full key equality.
    pub fn contains_key<'a, Q, K>(&self, key: &Q, key_at: impl Fn(usize) -> &'a K) -> bool
    where
        K: Borrow<Q> + 'a + ?Sized,
        Q: Eq + Hash + ?Sized,
    {
        self.get(key, key_at).is_some()
    }

    /// Add one handle to the open-addressed table after fallible reservation.
    ///
    /// Returns `false` when an exactly equal key is already indexed.
    pub fn try_insert<'a, Q, K>(
        &mut self,
        key: &Q,
        index: usize,
        key_at: impl Fn(usize) -> &'a K,
    ) -> Result<bool, StateKeyIndexError>
    where
        K: Borrow<Q> + 'a + ?Sized,
        Q: Eq + Hash + ?Sized,
    {
        if self.get(key, &key_at).is_some() {
            return Ok(false);
        }
        self.ensure_capacity()?;
        Entry {
            hash: self.hash(key),
            index,
        }
        .place(&mut self.slots);
        self.len += 1;
        Ok(true)
    }

    /// Add a handle after fallible reservation, using caller-owned key
    /// comparison for compact or segmented key storage.
    ///
    /// Returns `false` when the comparator finds an exactly equal key. Hashes
    /// only select probe candidates and never settle key identity.
    pub fn try_insert_by<Q: Hash + ?Sized>(
        &mut self,
        key: &Q,
        index: usize,
        matches: impl FnMut(usize, &Q) -> bool,
    ) -> Result<bool, StateKeyIndexError> {
        if self.get_by(key, matches).is_some() {
            return Ok(false);
        }
        self.ensure_capacity()?;
        Entry {
            hash: self.hash(key),
            index,
        }
        .place(&mut self.slots);
        self.len += 1;
        Ok(true)
    }

    /// Number of indexed exact keys.
    #[must_use]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether the index contains no handles.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Remove all handles while retaining the slot allocation.
    pub fn clear(&mut self) {
        self.slots.fill(None);
        self.len = 0;
    }

    /// Minimum power-of-two slot count required for this index to hold
    /// `additional` more exact keys at its maximum one-half load factor.
    pub fn planned_capacity_for(&self, additional: usize) -> Result<usize, StateKeyIndexError> {
        let target_len = self.len.checked_add(additional).ok_or(StateKeyIndexError)?;
        Self::capacity_for_len(target_len)
    }

    /// Slot capacity available before the next table growth.
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.slots.len()
    }

    /// Retained slot-array bytes for resident-capacity measurements.
    #[must_use]
    pub fn resident_capacity_bytes(&self) -> usize {
        self.slots
            .capacity()
            .saturating_mul(Self::slot_entry_size_bytes())
    }

    /// Slot-array bytes required for a planned capacity.
    #[must_use]
    pub fn resident_bytes_for_capacity(capacity: usize) -> Result<usize, StateKeyIndexError> {
        capacity
            .checked_mul(Self::slot_entry_size_bytes())
            .ok_or(StateKeyIndexError)
    }

    /// Fallibly reserve slots for `additional` exact keys.
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), StateKeyIndexError> {
        if additional == 0 {
            return Ok(());
        }
        let target_len = self.len.checked_add(additional).ok_or(StateKeyIndexError)?;
        self.ensure_capacity_for(target_len)
    }

    fn ensure_capacity(&mut self) -> Result<(), StateKeyIndexError> {
        self.ensure_capacity_for(self.len.checked_add(1).ok_or(StateKeyIndexError)?)
    }

    fn ensure_capacity_for(&mut self, target_len: usize) -> Result<(), StateKeyIndexError> {
        let next_capacity = Self::capacity_for_len(target_len)?;
        if next_capacity == 0 {
            return Ok(());
        }
        if self.slots.len() >= next_capacity {
            return Ok(());
        }
        let mut next = Vec::new();
        next.try_reserve_exact(next_capacity)
            .map_err(|_| StateKeyIndexError)?;
        next.resize_with(next_capacity, || None);
        for entry in self.slots.iter().flatten().copied() {
            entry.place(&mut next);
        }
        self.slots = next;
        Ok(())
    }

    fn capacity_for_len(target_len: usize) -> Result<usize, StateKeyIndexError> {
        if target_len == 0 {
            return Ok(0);
        }
        target_len
            .checked_mul(2)
            .ok_or(StateKeyIndexError)?
            .max(4)
            .checked_next_power_of_two()
            .ok_or(StateKeyIndexError)
    }

    fn hash<Q: Hash + ?Sized>(&self, key: &Q) -> NonZeroU64 {
        // Use zero for the empty slot without a separate discriminant.
        // Mapping a zero hash to one only adds a probe collision; lookup
        // still requires equality of the complete key.
        NonZeroU64::new(self.hasher.hash_one(key)).unwrap_or(NonZeroU64::MIN)
    }
}

#[cfg(any(test, feature = "test-support"))]
impl StateKeyIndex<CallbackBuildHasher> {
    /// Construct an index whose digest is supplied by a test probe.
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub(crate) fn with_hash(hash: fn(&[u8]) -> u64) -> Self {
        Self::with_hasher(CallbackBuildHasher(hash))
    }
}

#[cfg(test)]
mod tests {
    use super::StateKeyIndex;
    use ix_trace_rs::trace;
    use std::hash::{BuildHasher, Hasher};

    #[derive(Clone, Copy)]
    struct ConstantHash;

    struct ConstantHasher;

    impl BuildHasher for ConstantHash {
        type Hasher = ConstantHasher;

        fn build_hasher(&self) -> Self::Hasher {
            ConstantHasher
        }
    }

    impl Hasher for ConstantHasher {
        fn finish(&self) -> u64 {
            0
        }

        fn write(&mut self, _bytes: &[u8]) {}
    }

    #[test]
    #[trace("TC-1417", "FR-101-AC-20", "FR-1097-AC-8")]
    fn collisions_are_confirmed_by_full_keys_and_duplicates_keep_first_handle() {
        let keys = [b"first".to_vec(), b"second".to_vec()];
        let mut index = StateKeyIndex::with_hasher(ConstantHash);
        assert!(index.try_insert(&keys[0][..], 0, |at| &keys[at]).unwrap());
        assert!(index.try_insert(&keys[1][..], 1, |at| &keys[at]).unwrap());

        assert_eq!(index.get(&b"first"[..], |at| &keys[at]), Some(0));
        assert_eq!(index.get(&b"second"[..], |at| &keys[at]), Some(1));
        assert_eq!(index.get(&b"third"[..], |at| &keys[at]), None);
        assert!(!index.try_insert(&b"first"[..], 2, |at| &keys[at]).unwrap());
        assert_eq!(index.get(&b"first"[..], |at| &keys[at]), Some(0));
    }

    #[test]
    #[trace("TC-1417", "FR-1097-AC-8")]
    fn borrowed_comparator_checks_complete_arena_keys() {
        let keys = [b"first".to_vec(), b"second".to_vec()];
        let matches = |handle: usize, query: &[u8]| keys[handle].as_slice() == query;
        let mut index = StateKeyIndex::with_hasher(ConstantHash);
        assert!(index.try_insert_by(&b"first"[..], 0, matches).unwrap());
        assert!(index.try_insert_by(&b"second"[..], 1, matches).unwrap());
        assert_eq!(index.get_by(&b"first"[..], matches), Some(0));
        assert_eq!(index.get_by(&b"second"[..], matches), Some(1));
        assert_eq!(index.get_by(&b"third"[..], matches), None);
        assert!(!index.try_insert_by(&b"first"[..], 2, matches).unwrap());
        assert_eq!(index.get_by(&b"first"[..], matches), Some(0));
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn collision_probe_sequences_survive_fallible_table_growth() {
        let keys: Vec<Vec<u8>> = (0..80).map(|value| vec![value]).collect();
        let mut index = StateKeyIndex::with_hasher(ConstantHash);
        for (handle, key) in keys.iter().enumerate() {
            assert!(index
                .try_insert(key.as_slice(), handle, |at| &keys[at])
                .unwrap());
        }
        assert!(index.capacity() >= keys.len() * 2);
        for (handle, key) in keys.iter().enumerate() {
            assert_eq!(index.get(key.as_slice(), |at| &keys[at]), Some(handle));
        }
        assert!(!index
            .try_insert(keys[0].as_slice(), usize::MAX, |at| &keys[at])
            .unwrap());
        assert_eq!(index.len(), keys.len());
        assert!(index.resident_capacity_bytes() >= index.capacity());
    }
}
