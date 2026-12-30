// SPDX-License-Identifier: AGPL-3.0-or-later
//! Collision-safe exact membership indexes shared by state-store owners.

use std::collections::HashMap;
use std::hash::Hash;

use crate::state_key_index::StateKeyIndex;
use ix_trace_rs::implements;

/// Canonical fingerprint shared by retained keys and their borrowed projections.
///
/// This is an index accelerator only. Exact comparison remains authoritative.
/// Implementations must be stable across representations of the same logical
/// key and must not depend on Rust's generic `Hash` feed.
#[implements("FR-1097-AC-8")]
pub trait ExactKeyFingerprint {
    /// Return the stable semantic fingerprint.
    fn exact_key_fingerprint(&self) -> u64;
}

impl<T: ExactKeyFingerprint + ?Sized> ExactKeyFingerprint for &T {
    fn exact_key_fingerprint(&self) -> u64 {
        (**self).exact_key_fingerprint()
    }
}

impl ExactKeyFingerprint for u64 {
    fn exact_key_fingerprint(&self) -> u64 {
        *self
    }
}

/// Chunk-independent builder for the canonical byte-key fingerprint.
#[implements("FR-1097-AC-8")]
#[derive(Clone, Copy, Debug)]
pub struct ExactKeyFingerprintBuilder {
    state: u64,
    len: usize,
}

impl Default for ExactKeyFingerprintBuilder {
    fn default() -> Self {
        Self {
            state: 0xcbf2_9ce4_8422_2325,
            len: 0,
        }
    }
}

impl ExactKeyFingerprintBuilder {
    /// Add the next contiguous part of the logical key.
    pub fn update(&mut self, bytes: &[u8]) -> Option<()> {
        self.len = self.len.checked_add(bytes.len())?;
        for byte in bytes {
            self.state ^= u64::from(*byte);
            self.state = self.state.wrapping_mul(0x1_0000_0001_b3);
        }
        Some(())
    }

    /// Finish with the logical byte length framed into the fingerprint.
    #[must_use]
    pub fn finish(self) -> u64 {
        let fingerprint = self.state ^ u64::try_from(self.len).unwrap_or(u64::MAX).rotate_left(32);
        fingerprint.max(1)
    }
}

impl ExactKeyFingerprint for [u8] {
    fn exact_key_fingerprint(&self) -> u64 {
        let mut builder = ExactKeyFingerprintBuilder::default();
        let _ = builder.update(self);
        builder.finish()
    }
}

impl ExactKeyFingerprint for Vec<u8> {
    fn exact_key_fingerprint(&self) -> u64 {
        self.as_slice().exact_key_fingerprint()
    }
}

impl ExactKeyFingerprint for Box<[u8]> {
    fn exact_key_fingerprint(&self) -> u64 {
        self.as_ref().exact_key_fingerprint()
    }
}

impl<const N: usize> ExactKeyFingerprint for [u8; N] {
    fn exact_key_fingerprint(&self) -> u64 {
        self.as_slice().exact_key_fingerprint()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Fingerprint(u64);

impl Hash for Fingerprint {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

/// A failed index allocation or an invalid dense-domain/handle request.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ExactKeyIndexError {
    /// Allocation of the replacement index or collision bucket failed.
    #[error("exact key index allocation failed")]
    Allocation {
        /// Minimum requested bytes for the growth operation, when known.
        requested_bytes: usize,
    },
    /// A dense index was asked to use an empty domain or unrepresentable handle.
    #[error("exact key index request does not fit its admitted domain")]
    InvalidDomain,
}

/// A projection comparison failed, or the index could not publish the handle.
#[derive(Debug, Eq, PartialEq)]
pub enum ExactKeyIndexInsertError<E> {
    /// Exact comparison of a borrowed projection failed.
    Projection(E),
    /// Index allocation or dense-domain validation failed.
    Index(ExactKeyIndexError),
}

/// Collision-safe exact membership index with sparse and admitted dense modes.
///
/// The sparse table and dense slot/collision buckets share the same stable
/// fingerprint and exact comparator. The type owns handles only; key payloads
/// and discovery order remain with the caller.
#[derive(Debug)]
pub struct ExactKeyIndex {
    backend: ExactKeyIndexBackend,
}

#[derive(Debug)]
enum ExactKeyIndexBackend {
    Sparse(StateKeyIndex),
    Dense {
        slots: Vec<usize>,
        overflow: HashMap<Fingerprint, Vec<usize>>,
    },
}

impl Default for ExactKeyIndex {
    fn default() -> Self {
        Self {
            backend: ExactKeyIndexBackend::Sparse(StateKeyIndex::default()),
        }
    }
}

#[implements("FR-1097-AC-8")]
impl ExactKeyIndex {
    /// Create an exact sparse index with fallible hash-table growth.
    #[must_use]
    pub fn sparse() -> Self {
        Self::default()
    }

    /// Create an exact dense index for an explicitly admitted finite domain.
    pub fn dense(domain_size: usize) -> Result<Self, ExactKeyIndexError> {
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(domain_size)
            .map_err(|_| ExactKeyIndexError::Allocation {
                requested_bytes: domain_size.saturating_mul(std::mem::size_of::<usize>()),
            })?;
        slots.resize(domain_size, 0);
        Ok(Self {
            backend: ExactKeyIndexBackend::Dense {
                slots,
                overflow: HashMap::new(),
            },
        })
    }

    /// Whether this index uses an explicitly admitted finite slot domain.
    #[must_use]
    pub const fn is_dense(&self) -> bool {
        matches!(self.backend, ExactKeyIndexBackend::Dense { .. })
    }

    /// Bytes held by allocated index arrays, including unused capacity.
    #[must_use]
    pub fn retained_capacity_bytes(&self) -> usize {
        match &self.backend {
            ExactKeyIndexBackend::Sparse(index) => index.resident_capacity_bytes(),
            ExactKeyIndexBackend::Dense { slots, overflow } => slots
                .capacity()
                .saturating_mul(std::mem::size_of::<usize>())
                .saturating_add(
                    overflow
                        .capacity()
                        .saturating_mul(std::mem::size_of::<(Fingerprint, Vec<usize>)>()),
                )
                .saturating_add(overflow.values().fold(0_usize, |bytes, bucket| {
                    bytes.saturating_add(
                        bucket
                            .capacity()
                            .saturating_mul(std::mem::size_of::<usize>()),
                    )
                })),
        }
    }

    /// Current slot capacity of the selected exact-membership backend.
    #[must_use]
    pub fn capacity(&self) -> usize {
        match &self.backend {
            ExactKeyIndexBackend::Sparse(index) => index.capacity(),
            ExactKeyIndexBackend::Dense { slots, .. } => slots.len(),
        }
    }

    /// Planned sparse slot capacity after `additional` insertions.
    ///
    /// Dense indexes have a fixed primary slot array and therefore return its
    /// current size; collision buckets remain separately fallible.
    #[must_use]
    pub fn planned_capacity_for(&self, additional: usize) -> Option<usize> {
        match &self.backend {
            ExactKeyIndexBackend::Sparse(index) => index.planned_capacity_for(additional).ok(),
            ExactKeyIndexBackend::Dense { slots, .. } => Some(slots.len()),
        }
    }

    /// Full replacement bytes for the planned sparse table after growth.
    #[must_use]
    pub fn planned_sparse_replacement_bytes(&self, additional: usize) -> Option<usize> {
        let ExactKeyIndexBackend::Sparse(index) = &self.backend else {
            return None;
        };
        let capacity = index.planned_capacity_for(additional).ok()?;
        StateKeyIndex::<std::collections::hash_map::RandomState>::resident_bytes_for_capacity(
            capacity,
        )
        .ok()
    }

    /// Reserve sparse-table slots for a batch before the caller publishes keys.
    pub fn reserve_sparse_entries(&mut self, additional: usize) -> Result<(), ExactKeyIndexError> {
        let ExactKeyIndexBackend::Sparse(index) = &mut self.backend else {
            return Err(ExactKeyIndexError::InvalidDomain);
        };
        let requested_bytes = index
            .planned_capacity_for(additional)
            .ok()
            .and_then(|capacity| {
                StateKeyIndex::<std::collections::hash_map::RandomState>::
                    resident_bytes_for_capacity(capacity)
                    .ok()
            })
            .unwrap_or_else(|| std::mem::size_of::<usize>());
        index
            .try_reserve(additional)
            .map_err(|_| ExactKeyIndexError::Allocation { requested_bytes })
    }

    /// Remove all handles while retaining the selected backend's capacity.
    pub fn clear(&mut self) {
        match &mut self.backend {
            ExactKeyIndexBackend::Sparse(index) => index.clear(),
            ExactKeyIndexBackend::Dense { slots, overflow } => {
                slots.fill(0);
                overflow.clear();
            }
        }
    }

    /// Look up a generic borrowed projection using exact caller comparison.
    pub fn get_by<'a, K: ExactKeyFingerprint + 'a, Q: ExactKeyFingerprint + ?Sized, E>(
        &self,
        query: &Q,
        key_at: impl Fn(usize) -> Option<&'a K>,
        mut matches: impl FnMut(&K, &Q) -> Result<bool, E>,
    ) -> Result<Option<usize>, E> {
        match &self.backend {
            ExactKeyIndexBackend::Sparse(index) => {
                let fingerprint = Fingerprint(query.exact_key_fingerprint());
                let mut projection_error = None;
                let found = index.get_by(&fingerprint, |handle, _| {
                    let Some(stored) = key_at(handle) else {
                        return false;
                    };
                    match matches(stored, query) {
                        Ok(equal) => equal,
                        Err(error) => {
                            projection_error = Some(error);
                            true
                        }
                    }
                });
                match projection_error {
                    Some(error) => Err(error),
                    None => Ok(found),
                }
            }
            ExactKeyIndexBackend::Dense { slots, overflow } => {
                let query_fingerprint = query.exact_key_fingerprint();
                let Some(slot) = dense_slot(query_fingerprint, slots.len()) else {
                    return Ok(None);
                };
                let slot_entry = slots.get(slot).copied().filter(|handle| *handle != 0);
                let fingerprint = Fingerprint(query_fingerprint);
                if let Some(index) = slot_entry.map(|handle| handle - 1) {
                    if let Some(stored) = key_at(index) {
                        if stored.exact_key_fingerprint() == query_fingerprint
                            && matches(stored, query)?
                        {
                            return Ok(Some(index));
                        }
                    }
                }
                for index in overflow
                    .get(&fingerprint)
                    .into_iter()
                    .flat_map(|bucket| bucket.iter().copied())
                {
                    if let Some(stored) = key_at(index) {
                        if stored.exact_key_fingerprint() == query_fingerprint
                            && matches(stored, query)?
                        {
                            return Ok(Some(index));
                        }
                    }
                }
                Ok(None)
            }
        }
    }

    /// Insert a borrowed query and its stable external handle.
    pub fn try_insert_by<'a, K: ExactKeyFingerprint + 'a, Q: ExactKeyFingerprint + ?Sized, E>(
        &mut self,
        query: &Q,
        handle: usize,
        key_at: impl Fn(usize) -> Option<&'a K>,
        mut matches: impl FnMut(&K, &Q) -> Result<bool, E>,
    ) -> Result<bool, ExactKeyIndexInsertError<E>> {
        if self
            .get_by(query, &key_at, |stored, query| matches(stored, query))
            .map_err(ExactKeyIndexInsertError::Projection)?
            .is_some()
        {
            return Ok(false);
        }
        match &mut self.backend {
            ExactKeyIndexBackend::Sparse(index) => {
                let mut projection_error = None;
                let inserted = index.try_insert_by(
                    &Fingerprint(query.exact_key_fingerprint()),
                    handle,
                    |candidate, _| {
                        let Some(stored) = key_at(candidate) else {
                            return false;
                        };
                        match matches(stored, query) {
                            Ok(equal) => equal,
                            Err(error) => {
                                projection_error = Some(error);
                                true
                            }
                        }
                    },
                );
                if let Some(error) = projection_error {
                    return Err(ExactKeyIndexInsertError::Projection(error));
                }
                inserted.map_err(|_| {
                    let requested_bytes = index
                        .planned_capacity_for(1)
                        .ok()
                        .and_then(|capacity| {
                            StateKeyIndex::<std::collections::hash_map::RandomState>::
                                resident_bytes_for_capacity(capacity)
                                .ok()
                        })
                        .unwrap_or_else(|| std::mem::size_of::<usize>());
                    ExactKeyIndexInsertError::Index(ExactKeyIndexError::Allocation {
                        requested_bytes,
                    })
                })
            }
            ExactKeyIndexBackend::Dense { slots, overflow } => {
                let slot = dense_slot(query.exact_key_fingerprint(), slots.len()).ok_or(
                    ExactKeyIndexInsertError::Index(ExactKeyIndexError::InvalidDomain),
                )?;
                let entry = slots.get_mut(slot).ok_or(ExactKeyIndexInsertError::Index(
                    ExactKeyIndexError::InvalidDomain,
                ))?;
                if *entry == 0 {
                    *entry = handle
                        .checked_add(1)
                        .ok_or(ExactKeyIndexInsertError::Index(
                            ExactKeyIndexError::InvalidDomain,
                        ))?;
                    Ok(true)
                } else {
                    let fingerprint = Fingerprint(query.exact_key_fingerprint());
                    if let Some(bucket) = overflow.get_mut(&fingerprint) {
                        let requested_bytes = bucket
                            .len()
                            .saturating_add(1)
                            .saturating_mul(std::mem::size_of::<usize>());
                        bucket.try_reserve(1).map_err(|_| {
                            ExactKeyIndexInsertError::Index(ExactKeyIndexError::Allocation {
                                requested_bytes,
                            })
                        })?;
                        bucket.push(handle);
                    } else {
                        let requested_bytes = overflow
                            .len()
                            .saturating_add(1)
                            .saturating_mul(std::mem::size_of::<(Fingerprint, Vec<usize>)>());
                        overflow.try_reserve(1).map_err(|_| {
                            ExactKeyIndexInsertError::Index(ExactKeyIndexError::Allocation {
                                requested_bytes,
                            })
                        })?;
                        let mut bucket = Vec::new();
                        bucket.try_reserve_exact(1).map_err(|_| {
                            ExactKeyIndexInsertError::Index(ExactKeyIndexError::Allocation {
                                requested_bytes: std::mem::size_of::<usize>(),
                            })
                        })?;
                        bucket.push(handle);
                        overflow.insert(fingerprint, bucket);
                    }
                    Ok(true)
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::ExactKeyFingerprintBuilder;

    #[test]
    fn fingerprint_is_independent_of_chunk_boundaries_and_frames_length() {
        let mut whole = ExactKeyFingerprintBuilder::default();
        whole.update(b"canonical key").unwrap();

        let mut split = ExactKeyFingerprintBuilder::default();
        split.update(b"canonical").unwrap();
        split.update(b" ").unwrap();
        split.update(b"key").unwrap();

        let mut shorter = ExactKeyFingerprintBuilder::default();
        shorter.update(b"canonical ke").unwrap();

        assert_eq!(whole.finish(), split.finish());
        assert_ne!(whole.finish(), shorter.finish());
    }
}

fn dense_slot(fingerprint: u64, domain_size: usize) -> Option<usize> {
    (domain_size != 0)
        .then(|| usize::try_from(fingerprint % u64::try_from(domain_size).ok()?).ok())
        .flatten()
}
