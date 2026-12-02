// SPDX-License-Identifier: AGPL-3.0-or-later
//! A compact lookup index for canonical model keys retained by a graph.
//!
//! The graph owns each full key once because reports and certificates expose
//! those bytes. The seen index stores only a 64-bit hash and node handles;
//! every hit is confirmed against the graph's full canonical bytes.

use std::collections::HashMap;

#[derive(Debug)]
pub(super) struct StateKeyIndex {
    buckets: HashMap<u64, Bucket>,
    hash: fn(&[u8]) -> u64,
}

#[derive(Debug)]
enum Bucket {
    One(usize),
    Many(Vec<usize>),
}

impl StateKeyIndex {
    pub(super) fn new() -> Self {
        Self {
            buckets: HashMap::new(),
            hash: hash_key,
        }
    }

    #[cfg(test)]
    fn with_hash(hash: fn(&[u8]) -> u64) -> Self {
        Self {
            buckets: HashMap::new(),
            hash,
        }
    }

    pub(super) fn get<'a>(
        &'a self,
        key: &[u8],
        key_at: impl Fn(usize) -> &'a [u8],
    ) -> Option<usize> {
        match self.buckets.get(&(self.hash)(key))? {
            Bucket::One(index) if key_at(*index) == key => Some(*index),
            Bucket::One(_) => None,
            Bucket::Many(indices) => indices.iter().copied().find(|index| key_at(*index) == key),
        }
    }

    pub(super) fn contains_key<'a>(
        &'a self,
        key: &[u8],
        key_at: impl Fn(usize) -> &'a [u8],
    ) -> bool {
        self.get(key, key_at).is_some()
    }

    pub(super) fn insert<'a>(
        &mut self,
        key: &[u8],
        index: usize,
        key_at: impl Fn(usize) -> &'a [u8],
    ) {
        let bucket = self
            .buckets
            .entry((self.hash)(key))
            .or_insert(Bucket::One(index));
        match bucket {
            Bucket::One(existing) => {
                if key_at(*existing) != key {
                    *bucket = Bucket::Many(vec![*existing, index]);
                }
            }
            Bucket::Many(indices) => {
                if !indices.iter().any(|existing| key_at(*existing) == key) {
                    indices.push(index);
                }
            }
        }
    }
}

fn hash_key(key: &[u8]) -> u64 {
    key.iter().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

#[cfg(test)]
mod tests {
    use super::StateKeyIndex;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-1417", "FR-101-AC-20")]
    fn collisions_are_confirmed_by_full_canonical_bytes() {
        let keys = [b"first".to_vec(), b"second".to_vec()];
        let mut index = StateKeyIndex::with_hash(|_| 0);
        index.insert(&keys[0], 0, |at| &keys[at]);
        index.insert(&keys[1], 1, |at| &keys[at]);

        assert_eq!(index.get(b"first", |at| &keys[at]), Some(0));
        assert_eq!(index.get(b"second", |at| &keys[at]), Some(1));
        assert_eq!(index.get(b"third", |at| &keys[at]), None);

        index.insert(b"first", 2, |at| &keys[at]);
        assert_eq!(index.get(b"first", |at| &keys[at]), Some(0));
    }
}
