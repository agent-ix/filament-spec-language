// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared collision-safe indices for exact state identity.

use ix_trace_rs::implements;
use std::borrow::Borrow;
use std::collections::hash_map::RandomState;
use std::collections::HashMap;
#[cfg(any(test, feature = "test-support"))]
use std::hash::Hasher;
use std::hash::{BuildHasher, Hash};

/// A fallible growth failure for an exact state-key index.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("exact state-key index allocation failed")]
pub struct StateKeyIndexError;

/// An exact-key index storing stable external handles, never key copies.
///
/// Hashes select a collision bucket only. Every lookup compares the complete
/// borrowed key supplied by `key_at` before returning a handle. Callers own
/// keys and discovery order separately.
#[derive(Debug)]
pub struct StateKeyIndex<S = RandomState> {
    buckets: HashMap<u64, Bucket>,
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

#[derive(Debug)]
enum Bucket {
    One(usize),
    Many(Vec<usize>),
}

impl Default for StateKeyIndex<RandomState> {
    fn default() -> Self {
        Self::with_hasher(RandomState::new())
    }
}

#[implements("FR-1097-AC-8")]
impl<S: BuildHasher> StateKeyIndex<S> {
    /// Construct an empty exact-key index with the provided hasher.
    #[must_use]
    pub fn with_hasher(hasher: S) -> Self {
        Self {
            buckets: HashMap::new(),
            hasher,
        }
    }

    /// Find the handle for a complete borrowed key.
    pub fn get<'a, Q, K>(&self, key: &Q, key_at: impl Fn(usize) -> &'a K) -> Option<usize>
    where
        K: Borrow<Q> + 'a + ?Sized,
        Q: Eq + Hash + ?Sized,
    {
        let hash = self.hash(key);
        match self.buckets.get(&hash)? {
            Bucket::One(index) if key_at(*index).borrow() == key => Some(*index),
            Bucket::One(_) => None,
            Bucket::Many(indices) => indices
                .iter()
                .copied()
                .find(|index| key_at(*index).borrow() == key),
        }
    }

    /// Test membership using full key equality.
    pub fn contains_key<'a, Q, K>(&self, key: &Q, key_at: impl Fn(usize) -> &'a K) -> bool
    where
        K: Borrow<Q> + 'a + ?Sized,
        Q: Eq + Hash + ?Sized,
    {
        self.get(key, key_at).is_some()
    }

    /// Add one handle to the matching hash bucket after fallible reservation.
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
        let hash = self.hash(key);
        if self
            .buckets
            .get(&hash)
            .is_some_and(|bucket| bucket.contains(key, &key_at))
        {
            return Ok(false);
        }

        match self.buckets.get_mut(&hash) {
            Some(Bucket::One(existing)) => {
                let mut indices = Vec::new();
                indices
                    .try_reserve_exact(2)
                    .map_err(|_| StateKeyIndexError)?;
                indices.push(*existing);
                indices.push(index);
                self.buckets.insert(hash, Bucket::Many(indices));
            }
            Some(Bucket::Many(indices)) => {
                indices.try_reserve(1).map_err(|_| StateKeyIndexError)?;
                indices.push(index);
            }
            None => {
                self.buckets
                    .try_reserve(1)
                    .map_err(|_| StateKeyIndexError)?;
                self.buckets.insert(hash, Bucket::One(index));
            }
        }
        Ok(true)
    }

    /// Number of distinct hash buckets, for capacity diagnostics.
    #[must_use]
    pub fn bucket_count(&self) -> usize {
        self.buckets.len()
    }

    fn hash<Q: Hash + ?Sized>(&self, key: &Q) -> u64 {
        self.hasher.hash_one(key)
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

impl Bucket {
    fn contains<'a, Q, K>(&self, key: &Q, key_at: &impl Fn(usize) -> &'a K) -> bool
    where
        K: Borrow<Q> + 'a + ?Sized,
        Q: Eq + ?Sized,
    {
        match self {
            Self::One(index) => key_at(*index).borrow() == key,
            Self::Many(indices) => indices.iter().any(|index| key_at(*index).borrow() == key),
        }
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
}
