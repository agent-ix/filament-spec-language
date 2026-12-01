// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101: an order-independent index for states whose canonical keys live in
//! the explorer's node vector.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, DefaultHasher, Hash, Hasher};

use ix_trace_rs::implements;

type FixedState = BuildHasherDefault<DefaultHasher>;

/// An index bucketed by a deterministic hash, with node-owned keys providing
/// full equality checks. The index never stores canonical key bytes.
pub struct SeenIndex {
    first: Option<(u64, usize)>,
    buckets: Option<Box<HashMap<u64, usize, FixedState>>>,
    collisions: Option<Box<HashMap<u64, Vec<usize>, FixedState>>>,
    #[cfg(feature = "test-support")]
    probe: Option<SeenSetProbe>,
}

impl Default for SeenIndex {
    fn default() -> Self {
        Self {
            first: None,
            buckets: None,
            collisions: None,
            #[cfg(feature = "test-support")]
            probe: CURRENT_PROBE.with(std::cell::Cell::get),
        }
    }
}

impl SeenIndex {
    /// Returns the node index whose key equals `key`, if the bucket contains
    /// one. `key_at` reads the full key from the node that owns it.
    #[implements("FR-101-AC-20")]
    pub fn find<K: Hash + ?Sized>(
        &self,
        key: &K,
        mut matches: impl FnMut(usize, &K) -> bool,
    ) -> Option<usize> {
        let hash = self.hash(key);
        if let Some((first_hash, first)) = self.first {
            if first_hash == hash && matches(first, key) {
                return Some(first);
            }
        }
        if let Some(first) = self
            .buckets
            .as_ref()
            .and_then(|buckets| buckets.get(&hash))
            .copied()
        {
            if matches(first, key) {
                return Some(first);
            }
        }
        self.collisions
            .as_ref()?
            .get(&hash)?
            .iter()
            .copied()
            .find(|index| matches(*index, key))
    }

    /// Adds a node index to the bucket for `key`. Call after `find` reports
    /// that the full key is new.
    #[implements("FR-101-AC-20")]
    pub fn insert<K: Hash + ?Sized>(&mut self, key: &K, index: usize) {
        let hash = self.hash(key);
        if let Some((first_hash, _)) = self.first {
            if first_hash == hash
                || self
                    .buckets
                    .as_ref()
                    .is_some_and(|buckets| buckets.contains_key(&hash))
            {
                self.collisions
                    .get_or_insert_with(|| Box::new(HashMap::with_hasher(FixedState::default())))
                    .entry(hash)
                    .or_default()
                    .push(index);
            } else {
                self.buckets
                    .get_or_insert_with(|| Box::new(HashMap::with_hasher(FixedState::default())))
                    .insert(hash, index);
            }
        } else {
            self.first = Some((hash, index));
        }
    }

    fn hash<K: Hash + ?Sized>(&self, key: &K) -> u64 {
        #[cfg(feature = "test-support")]
        if let Some(hash) = self.probe.and_then(|probe| probe.hash) {
            let mut bytes = HashBytes::default();
            key.hash(&mut bytes);
            return hash(&bytes.0);
        }
        let mut hasher = DefaultHasher::new();
        key.hash(&mut hasher);
        hasher.finish()
    }
}

#[cfg(feature = "test-support")]
/// Test-only control for whether a simulation engine packs states.
#[derive(Clone, Copy, Debug, Default)]
pub enum Packing {
    /// Use the engine's default representation.
    #[default]
    Auto,
    /// Keep states unpacked.
    Off,
}

/// Test-only controls for seen-set hash collisions and state packing.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Default)]
pub struct SeenSetProbe {
    /// Replacement hash over a key encoding. A constant function forces
    /// every key into one collision bucket.
    pub hash: Option<fn(&[u8]) -> u64>,
    /// Whether the engine uses its default packed representation.
    pub packing: Packing,
}

#[cfg(feature = "test-support")]
thread_local! {
    static CURRENT_PROBE: std::cell::Cell<Option<SeenSetProbe>> = const {
        std::cell::Cell::new(None)
    };
}

/// Runs `run` with a probe that is captured by seen indexes created on this
/// thread. It is available only to tests and is never part of a request.
#[cfg(feature = "test-support")]
pub fn with_seen_set_probe<T>(probe: SeenSetProbe, run: impl FnOnce() -> T) -> T {
    struct Restore(Option<SeenSetProbe>);
    impl Drop for Restore {
        fn drop(&mut self) {
            CURRENT_PROBE.with(|current| current.set(self.0));
        }
    }

    let previous = CURRENT_PROBE.with(|current| current.replace(Some(probe)));
    let _restore = Restore(previous);
    run()
}

#[cfg(feature = "test-support")]
#[derive(Default)]
struct HashBytes(Vec<u8>);

#[cfg(feature = "test-support")]
impl Hasher for HashBytes {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }
}

#[cfg(all(test, feature = "test-support"))]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn constant_hash(_: &[u8]) -> u64 {
        0
    }

    fn sum_hash(bytes: &[u8]) -> u64 {
        bytes.iter().map(|byte| u64::from(*byte)).sum()
    }

    fn length_hash(bytes: &[u8]) -> u64 {
        u64::try_from(bytes.len()).unwrap_or(u64::MAX)
    }

    #[test]
    #[trace("TC-1417", "FR-101-AC-20")]
    fn hash_collisions_compare_the_full_key_bytes() {
        let keys = [b"first".to_vec(), b"second".to_vec(), b"third".to_vec()];
        for hash in [constant_hash as fn(&[u8]) -> u64, sum_hash, length_hash] {
            with_seen_set_probe(
                SeenSetProbe {
                    hash: Some(hash),
                    packing: Packing::Off,
                },
                || {
                    let mut seen = SeenIndex::default();
                    let mut admitted: Vec<Vec<u8>> = Vec::new();
                    for key in &keys {
                        let found = seen.find(key, |index, query| {
                            admitted[index].as_slice() == query.as_slice()
                        });
                        if found.is_none() {
                            let index = admitted.len();
                            admitted.push(key.clone());
                            seen.insert(key, index);
                        }
                    }
                    assert_eq!(admitted, keys);
                    assert_eq!(
                        seen.find(&keys[1], |index, query| {
                            admitted[index].as_slice() == query.as_slice()
                        }),
                        Some(1)
                    );
                    assert_eq!(
                        seen.find(&b"different".to_vec(), |index, query| {
                            admitted[index].as_slice() == query.as_slice()
                        }),
                        None
                    );
                },
            );
        }
    }
}
