// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255-AC-75: an optional evaluator cache bounded in retained bytes.
//!
//! Every entry holds a [`StorageLease`] on the route's cache owner
//! (`storage.cache_bytes`), reserved before the entry is inserted and
//! released when it is evicted, replaced or dropped. An entry larger than the
//! owner's free room plus this cache's own bytes (other caches share the
//! owner, or the entry alone exceeds the bound) is skipped without evicting
//! anything; any other entry that does not fit evicts the oldest entries of
//! this cache, first in first out, until it fits. An
//! optional cache never stops its caller: a skipped entry is recomputed on the
//! next read, so the answer is the one the caller returns with the cache off,
//! and a bound of 0 is the cache off. Every hit polls cancellation first (R7,
//! R10), so a run served only from hits still observes a cancel.

use alloc::collections::BTreeMap;
use core::borrow::Borrow;

use filament_exact::{
    length_amount, Cancel, CancelCause, StorageBudget, StorageClass, StorageLease,
};
use ix_trace_rs::implements;

use crate::setting::Setting;

/// The cache owner of one route with `bound` live bytes, shared by clone
/// among the route's caches.
#[must_use]
pub fn cache_owner(bound: u64) -> StorageBudget {
    StorageBudget::new(StorageClass::Cache, bound)
}

/// The cache owner at the published `storage.cache_bytes` default.
#[must_use]
pub fn default_cache_owner() -> StorageBudget {
    cache_owner(Setting::StorageCacheBytes.default_bound().unwrap_or(0))
}

/// What [`BoundedCache::insert`] did with an entry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Admission {
    /// The entry is cached, after evicting `evicted` older entries.
    Cached {
        /// Older entries evicted to make room.
        evicted: usize,
    },
    /// The entry did not fit even with this cache empty and is not cached.
    Skipped,
}

struct Entry<V> {
    value: V,
    sequence: u64,
    lease: StorageLease,
}

/// A first-in-first-out cache whose entries each hold a lease on the route's
/// cache owner.
pub struct BoundedCache<K, V> {
    entries: BTreeMap<K, Entry<V>>,
    order: BTreeMap<u64, K>,
    next_sequence: u64,
    held: u64,
    owner: StorageBudget,
}

impl<K: core::fmt::Debug, V> core::fmt::Debug for BoundedCache<K, V> {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter
            .debug_struct("BoundedCache")
            .field("entries", &self.entries.len())
            .field("owner", &self.owner)
            .finish()
    }
}

impl<K: Clone + Ord, V> BoundedCache<K, V> {
    /// An empty cache reserving against `owner`.
    #[must_use]
    pub fn new(owner: StorageBudget) -> Self {
        Self {
            entries: BTreeMap::new(),
            order: BTreeMap::new(),
            next_sequence: 0,
            held: 0,
            owner,
        }
    }

    /// The cache owner this cache reserves against.
    #[must_use]
    pub const fn owner(&self) -> &StorageBudget {
        &self.owner
    }

    /// The bytes an entry with `payload` heap bytes reserves: the payload
    /// plus the entry's own slots in the lookup and order maps.
    #[must_use]
    pub fn entry_bytes(payload: u64) -> u64 {
        let slots = core::mem::size_of::<K>()
            .saturating_mul(2)
            .saturating_add(core::mem::size_of::<Entry<V>>())
            .saturating_add(core::mem::size_of::<u64>());
        payload.saturating_add(length_amount(slots))
    }

    /// The cached value of `key`, after polling `cancel`, the run's
    /// cancellation handle (`None` for a run that has none). A miss does not
    /// poll: the caller's computation polls on its own.
    ///
    /// # Errors
    ///
    /// The observed cause when `cancel` is tripped and `key` is cached, so a
    /// cached value is never returned after a cancel.
    #[implements("FR-255-AC-75")]
    pub fn get<Q>(&self, key: &Q, cancel: Option<&Cancel>) -> Result<Option<&V>, CancelCause>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        let Some(entry) = self.entries.get(key) else {
            return Ok(None);
        };
        if let Some(cancel) = cancel {
            if cancel.poll() {
                if let Some(cause) = cancel.cause() {
                    return Err(cause);
                }
            }
        }
        Ok(Some(&entry.value))
    }

    /// Whether `key` is cached. Never polls and never exposes the value.
    pub fn contains<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.entries.contains_key(key)
    }

    /// Cache `value` under `key`, reserving [`Self::entry_bytes`] of
    /// `payload` before insertion. `payload` is the entry's heap bytes: the
    /// key's twice, since the lookup and order maps each hold a copy, and the
    /// value's. An entry already under `key` is replaced
    /// and its bytes released first. An entry larger than the owner's free
    /// room plus this cache's own bytes can never fit and is skipped before
    /// anything is evicted; otherwise older entries are evicted, oldest
    /// first, until the reservation fits.
    #[implements("FR-255-AC-75")]
    pub fn insert(&mut self, key: K, value: V, payload: u64) -> Admission {
        self.insert_with(key, payload, || value)
    }

    /// Cache a value built after its byte reservation succeeds.
    ///
    /// A cache entry that cannot fit is skipped without calling `build`, so
    /// the optional cache does not allocate its value before admission.
    #[implements("FR-255-AC-75")]
    pub fn insert_with(&mut self, key: K, payload: u64, build: impl FnOnce() -> V) -> Admission {
        self.remove(&key);
        let bytes = Self::entry_bytes(payload);
        let free = self.owner.bound().saturating_sub(self.owner.live());
        if bytes > free.saturating_add(self.held) {
            return Admission::Skipped;
        }
        let mut evicted = 0;
        let lease = loop {
            if let Ok(lease) = self.owner.reserve(bytes) {
                break lease;
            }
            if !self.evict_oldest() {
                return Admission::Skipped;
            }
            evicted += 1;
        };
        let value = build();
        self.held = self.held.saturating_add(bytes);
        let sequence = self.next_sequence;
        self.next_sequence = self.next_sequence.wrapping_add(1);
        self.order.insert(sequence, key.clone());
        self.entries.insert(
            key,
            Entry {
                value,
                sequence,
                lease,
            },
        );
        Admission::Cached { evicted }
    }

    /// Remove `key`'s entry, releasing its bytes.
    pub fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        let entry = self.entries.remove(key)?;
        self.order.remove(&entry.sequence);
        self.held = self.held.saturating_sub(entry.lease.bytes());
        Some(entry.value)
    }

    /// Drop every entry, releasing its bytes.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.order.clear();
        self.held = 0;
    }

    /// The cached values, by key. Never polls: for inspection, not reuse.
    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.entries.values().map(|entry| &entry.value)
    }

    /// The number of cached entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether no entry is cached.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn evict_oldest(&mut self) -> bool {
        let Some((_, key)) = self.order.pop_first() else {
            return false;
        };
        if let Some(entry) = self.entries.remove(&key) {
            self.held = self.held.saturating_sub(entry.lease.bytes());
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{vec, vec::Vec};
    use ix_trace_rs::trace;

    fn entry() -> u64 {
        BoundedCache::<u32, u32>::entry_bytes(0)
    }

    #[test]
    #[trace("TC-3312", "FR-255-AC-75")]
    fn entries_reserve_before_insert_and_release_on_drop() {
        let owner = cache_owner(entry() * 4);
        let mut cache = BoundedCache::<u32, u32>::new(owner.clone());
        assert_eq!(cache.insert(1, 10, 0), Admission::Cached { evicted: 0 });
        assert_eq!(cache.insert(2, 20, 0), Admission::Cached { evicted: 0 });
        assert_eq!(owner.live(), entry() * 2);
        assert_eq!(cache.insert(1, 11, 0), Admission::Cached { evicted: 0 });
        assert_eq!(
            owner.live(),
            entry() * 2,
            "a replaced entry releases its bytes"
        );
        assert_eq!(cache.remove(&2), Some(20));
        assert_eq!(owner.live(), entry());
        cache.clear();
        assert_eq!(owner.live(), 0);
        cache.insert(3, 30, 0);
        assert_eq!(cache.values().copied().collect::<Vec<_>>(), vec![30]);
        drop(cache);
        assert_eq!(owner.live(), 0);
    }

    #[test]
    #[trace("TC-3312", "FR-255-AC-75")]
    fn a_full_cache_evicts_oldest_first_then_skips_what_cannot_fit() {
        let owner = cache_owner(entry() * 2);
        let mut cache = BoundedCache::<u32, u32>::new(owner.clone());
        cache.insert(1, 10, 0);
        cache.insert(2, 20, 0);
        assert_eq!(cache.insert(3, 30, 0), Admission::Cached { evicted: 1 });
        let cancel = Cancel::new();
        assert_eq!(
            cache.get(&1, Some(&cancel)),
            Ok(None),
            "the oldest entry went first"
        );
        assert_eq!(cache.get(&2, Some(&cancel)), Ok(Some(&20)));
        assert_eq!(cache.get(&3, Some(&cancel)), Ok(Some(&30)));
        assert_eq!(cache.insert(4, 40, entry() * 2), Admission::Skipped);
        assert_eq!(
            cache.len(),
            2,
            "an entry that can never fit is skipped before anything is evicted"
        );
        assert_eq!(cache.get(&2, Some(&cancel)), Ok(Some(&20)));
        assert_eq!(cache.get(&3, Some(&cancel)), Ok(Some(&30)));
        assert_eq!(owner.live(), entry() * 2);
    }

    #[test]
    #[trace("TC-3312", "FR-255-AC-75")]
    fn an_unadmittable_value_is_not_built() {
        let owner = cache_owner(0);
        let mut cache = BoundedCache::<u32, Vec<u8>>::new(owner.clone());
        let mut built = false;
        assert_eq!(
            cache.insert_with(1, 1, || {
                built = true;
                vec![0]
            }),
            Admission::Skipped
        );
        assert!(!built);
        assert!(cache.is_empty());
        assert_eq!(owner.live(), 0);
    }

    #[test]
    #[trace("TC-3312", "FR-255-AC-75")]
    fn caches_sharing_one_owner_skip_when_only_the_other_holds_bytes() {
        let owner = cache_owner(entry() * 2);
        let mut first = BoundedCache::<u32, u32>::new(owner.clone());
        let mut second = BoundedCache::<u32, u32>::new(owner.clone());
        assert_eq!(first.insert(1, 10, 0), Admission::Cached { evicted: 0 });
        assert_eq!(second.insert(1, 10, 0), Admission::Cached { evicted: 0 });
        assert_eq!(
            second.insert(2, 20, entry()),
            Admission::Skipped,
            "the room plus this cache's own bytes is too small, so its entry survives"
        );
        assert_eq!(second.len(), 1);
        drop(first);
        second.clear();
        assert_eq!(second.insert(1, 10, 0), Admission::Cached { evicted: 0 });
    }

    #[test]
    #[trace("TC-3312", "FR-255-AC-75")]
    fn a_zero_bound_is_the_cache_off() {
        let owner = cache_owner(0);
        let mut cache = BoundedCache::<u32, u32>::new(owner.clone());
        assert_eq!(cache.insert(1, 10, 0), Admission::Skipped);
        assert_eq!(cache.get(&1, None), Ok(None));
        assert_eq!(owner.live(), 0);
    }

    #[test]
    #[trace("TC-3312", "FR-255-AC-75")]
    fn a_hit_polls_cancellation_and_hides_the_value() {
        let cancel = Cancel::new();
        let mut cache = BoundedCache::<u32, u32>::new(cache_owner(entry()));
        cache.insert(1, 10, 0);
        assert_eq!(cache.get(&1, Some(&cancel)), Ok(Some(&10)));
        cancel.cancel(CancelCause::Deadline);
        assert_eq!(cache.get(&1, Some(&cancel)), Err(CancelCause::Deadline));
        assert_eq!(
            cache.get(&2, Some(&cancel)),
            Ok(None),
            "a miss leaves polling to the computation"
        );
    }

    /// Answers read through the cache equal the uncached answers at every
    /// bound, cache off, one entry and the default.
    #[test]
    #[trace("TC-3312", "FR-255-AC-75")]
    fn answers_are_the_same_at_every_bound() {
        let square = |n: u32| n * n;
        let reads: Vec<u32> = vec![1, 2, 1, 3, 2, 1, 4, 4, 3];
        let uncached: Vec<u32> = reads.iter().map(|n| square(*n)).collect();
        for owner in [cache_owner(0), cache_owner(entry()), default_cache_owner()] {
            let cancel = Cancel::new();
            let mut cache = BoundedCache::<u32, u32>::new(owner);
            let cached: Vec<u32> = reads
                .iter()
                .map(|n| {
                    if let Some(hit) = cache.get(n, Some(&cancel)).expect("not cancelled") {
                        return *hit;
                    }
                    let value = square(*n);
                    cache.insert(*n, value, 0);
                    value
                })
                .collect();
            assert_eq!(cached, uncached);
        }
    }
}
