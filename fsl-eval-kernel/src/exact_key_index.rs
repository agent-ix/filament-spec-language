// SPDX-License-Identifier: AGPL-3.0-or-later
//! Collision-safe exact membership indexes shared by state-store owners.

use std::collections::HashMap;
use std::convert::Infallible;
use std::fs::File;
use std::hash::Hash;
use std::sync::Arc;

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

/// Structured failure returned by a spill-backed key owner.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExactKeyStorageFailure {
    /// The storage owner that failed.
    pub store: &'static str,
    /// The operation that failed.
    pub operation: &'static str,
    /// Stable, path-free failure category.
    pub category: &'static str,
    /// Segment affected by the operation, if any.
    pub segment: Option<u64>,
    /// Requested bytes for an allocation refusal, if known.
    pub requested_bytes: Option<u64>,
}

/// Stable failure while reading or retaining the exact bytes of a key.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ExactKeyAccessError {
    /// A key source could not provide its complete logical bytes.
    #[error("exact key byte read failed")]
    Read,
    /// A key could not be atomically published by its backend.
    #[error("exact key backend write failed")]
    Write,
    /// A key buffer or index could not grow.
    #[error("exact key storage allocation failed")]
    Allocation {
        /// Minimum requested bytes for the failed growth, when known.
        requested_bytes: usize,
    },
    /// A handle does not name a key owned by this backend.
    #[error("exact key handle is not owned by this backend")]
    UnknownHandle,
    /// A backend received a different byte identity at an occupied handle.
    #[error("exact key backend handle identity mismatch")]
    KeyMismatch,
    /// A spill-backed key owner failed with a structured storage cause.
    #[error("exact key backing storage failed")]
    Storage(ExactKeyStorageFailure),
}

/// Failure while probing retained handles by a caller-owned identity.
#[derive(Debug)]
pub enum ExactKeyProbeError<E> {
    /// The selected backend could not read its index.
    Access(ExactKeyAccessError),
    /// The caller could not compare a retained identity.
    Comparison(E),
}

/// Borrowed exact-key bytes that may be visited in arbitrary chunk boundaries.
pub trait ExactKeyView {
    /// Stable semantic fingerprint of this complete borrowed identity.
    ///
    /// Implementations with a different canonical index fingerprint should
    /// override this method; exact bytes still decide equality.
    fn exact_key_fingerprint(&self) -> Result<u64, ExactKeyAccessError> {
        fingerprint_exact_key_chunks(self)
    }

    /// Visit every logical byte, in order, without materializing a contiguous copy.
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>;

    /// Logical key length in bytes.
    fn exact_len(&self) -> Result<u64, ExactKeyAccessError>;

    /// Retain the complete byte sequence, for publication after an exact miss.
    fn retain_bytes(&self) -> Result<Vec<u8>, ExactKeyAccessError> {
        let length = usize::try_from(self.exact_len()?).map_err(|_| ExactKeyAccessError::Read)?;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(length)
            .map_err(|_| ExactKeyAccessError::Allocation {
                requested_bytes: length,
            })?;
        self.visit_chunks(&mut |chunk| {
            if chunk.len() > length - bytes.len() {
                return Err(ExactKeyAccessError::Read);
            }
            bytes.extend_from_slice(chunk);
            Ok(())
        })?;
        if bytes.len() != length {
            return Err(ExactKeyAccessError::Read);
        }
        Ok(bytes)
    }

    /// Read one logical range without retaining bytes beyond the caller's buffer.
    fn read_at(&self, offset: u64, output: &mut [u8]) -> Result<usize, ExactKeyAccessError> {
        let mut position = 0_u64;
        let mut copied = 0_usize;
        self.visit_chunks(&mut |chunk| {
            let chunk_len = u64::try_from(chunk.len()).map_err(|_| ExactKeyAccessError::Read)?;
            let chunk_end = position
                .checked_add(chunk_len)
                .ok_or(ExactKeyAccessError::Read)?;
            if copied < output.len() && chunk_end > offset {
                let start = usize::try_from(offset.saturating_sub(position))
                    .map_err(|_| ExactKeyAccessError::Read)?;
                let available = chunk.len().saturating_sub(start);
                let count = available.min(output.len() - copied);
                output[copied..copied + count].copy_from_slice(&chunk[start..start + count]);
                copied += count;
            }
            position = chunk_end;
            Ok(())
        })?;
        Ok(copied)
    }
}

impl ExactKeyView for [u8] {
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        visitor(self)
    }

    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        u64::try_from(self.len()).map_err(|_| ExactKeyAccessError::Read)
    }
}

impl ExactKeyView for Vec<u8> {
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        self.as_slice().visit_chunks(visitor)
    }

    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        self.as_slice().exact_len()
    }
}

impl ExactKeyView for Box<[u8]> {
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        self.as_ref().visit_chunks(visitor)
    }

    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        self.as_ref().exact_len()
    }
}

impl<const N: usize> ExactKeyView for [u8; N] {
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        self.as_slice().visit_chunks(visitor)
    }

    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        self.as_slice().exact_len()
    }
}

impl<K: ExactKeyView + ?Sized> ExactKeyView for &K {
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        (**self).visit_chunks(visitor)
    }

    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        (**self).exact_len()
    }

    fn read_at(&self, offset: u64, output: &mut [u8]) -> Result<usize, ExactKeyAccessError> {
        (**self).read_at(offset, output)
    }
}

/// Hash a complete logical key with the same framing regardless of chunk sizes.
pub fn exact_key_view_fingerprint<K: ExactKeyView + ?Sized>(
    key: &K,
) -> Result<u64, ExactKeyAccessError> {
    key.exact_key_fingerprint()
}

fn fingerprint_exact_key_chunks<K: ExactKeyView + ?Sized>(
    key: &K,
) -> Result<u64, ExactKeyAccessError> {
    let mut builder = ExactKeyFingerprintBuilder::default();
    let mut observed_len = 0_u64;
    key.visit_chunks(&mut |chunk| {
        builder.update(chunk).ok_or(ExactKeyAccessError::Read)?;
        observed_len = observed_len
            .checked_add(u64::try_from(chunk.len()).map_err(|_| ExactKeyAccessError::Read)?)
            .ok_or(ExactKeyAccessError::Read)?;
        Ok(())
    })?;
    if key.exact_len()? != observed_len {
        return Err(ExactKeyAccessError::Read);
    }
    Ok(builder.finish())
}

/// Compare complete logical bytes without copying either key.
pub fn exact_key_views_equal<S: ExactKeyView + ?Sized, Q: ExactKeyView + ?Sized>(
    stored: &S,
    query: &Q,
) -> Result<bool, ExactKeyAccessError> {
    if stored.exact_len()? != query.exact_len()? {
        return Ok(false);
    }
    let mut stored_chunk = [0_u8; 32];
    let mut query_chunk = [0_u8; 32];
    let mut offset = 0_u64;
    loop {
        let stored_len = stored.read_at(offset, &mut stored_chunk)?;
        let query_len = query.read_at(offset, &mut query_chunk)?;
        if stored_len != query_len {
            return Ok(false);
        }
        if stored_len == 0 {
            return Ok(offset == stored.exact_len()?);
        }
        if stored_chunk[..stored_len] != query_chunk[..query_len] {
            return Ok(false);
        }
        offset = offset
            .checked_add(u64::try_from(stored_len).map_err(|_| ExactKeyAccessError::Read)?)
            .ok_or(ExactKeyAccessError::Read)?;
    }
}

/// Owner of exact key bytes and their collision-safe index locations.
pub trait ExactKeyBackend<K> {
    /// Number of retained exact keys.
    fn len(&self) -> usize;

    /// Current capacity of the primary membership index.
    fn index_capacity(&self) -> usize {
        0
    }

    /// Look up an exact borrowed byte projection among byte entries.
    fn lookup<Q: ExactKeyView + ?Sized>(
        &self,
        query: &Q,
    ) -> Result<Option<usize>, ExactKeyAccessError>;

    /// Probe typed entries with a fingerprint, resolving collisions by full
    /// borrowed equality against each retained typed handle.
    #[implements("FR-1097-AC-8")]
    fn lookup_by<E>(
        &self,
        fingerprint: u64,
        equals_retained: impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<Option<usize>, ExactKeyProbeError<E>>;

    /// Reserve index and key-entry capacity before publication.
    fn reserve_insert(&mut self, additional: usize) -> Result<(), ExactKeyAccessError>;

    /// Publish a byte entry at its C2-assigned discovery handle. On error, the
    /// handle must remain absent from lookup and `len` must remain unchanged.
    fn insert(&mut self, key: K, handle: usize) -> Result<(), ExactKeyAccessError>;

    /// Publish a typed handle after an exact miss with the fingerprint used
    /// for the probe. `key` supplies backend metadata, while the caller
    /// retains the complete semantic identity for later comparisons.
    #[implements("FR-1097-AC-8")]
    fn insert_by_fingerprint(
        &mut self,
        key: K,
        fingerprint: u64,
        handle: usize,
    ) -> Result<(), ExactKeyAccessError>
    where
        K: ExactKeyFingerprint;

    /// Visit a retained key's bytes without exposing a disk offset as a state ID.
    fn visit_key<V>(&self, handle: usize, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>;

    /// Return a retained file-backed view when the key already lives in a
    /// stable spill segment. The range borrows the existing backing file and
    /// must not create another key spool.
    fn retained_file_range(
        &self,
        _handle: usize,
    ) -> Result<Option<(Arc<File>, u64, usize)>, ExactKeyAccessError> {
        Ok(None)
    }

    /// Resident bytes held by this backend's arrays and indexes.
    fn retained_capacity_bytes(&self) -> usize;

    /// Flush and close backend-owned transient files, if any.
    fn close(&mut self) -> Result<(), ExactKeyAccessError> {
        Ok(())
    }
}

/// Handle-only membership operations for a caller-retained typed identity.
/// Implementations share the byte backend's one collision-safe index and
/// store only the semantic fingerprint and C2 handle.
pub trait TypedExactKeyBackend<K> {
    /// Count of typed IDs published through this backend.
    fn typed_len(&self) -> usize;

    /// Find a fingerprint candidate using the caller's full identity check.
    fn lookup_by_fingerprint(
        &self,
        fingerprint: u64,
        equals_retained: &mut dyn FnMut(usize) -> bool,
    ) -> Result<Option<usize>, ExactKeyAccessError>;

    /// Preallocate index capacity for a miss with this fingerprint.
    fn reserve_typed_insert(&mut self, fingerprint: u64) -> Result<(), ExactKeyAccessError>;

    /// Publish a handle after lookup and retained-payload staging succeeded.
    fn insert_by_fingerprint(
        &mut self,
        fingerprint: u64,
        handle: usize,
    ) -> Result<(), ExactKeyAccessError>;
}

/// In-memory backend for exact keys that are also borrowed byte views.
#[derive(Debug)]
pub struct MemoryBackend<K> {
    keys: Vec<K>,
    index: ExactKeyIndex,
    typed_len: usize,
    typed_mode: bool,
}

// Tag only the private index handle. The key array and public discovery IDs
// use untagged handles, so both domains fit in the existing index slots.
const TYPED_INDEX_HANDLE: usize = 1 << (usize::BITS - 1);

impl<K> Default for MemoryBackend<K> {
    fn default() -> Self {
        Self {
            keys: Vec::new(),
            index: ExactKeyIndex::default(),
            typed_len: 0,
            typed_mode: false,
        }
    }
}

impl<K> MemoryBackend<K> {
    /// Create an empty sparse in-memory backend.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of retained key handles.
    #[must_use]
    pub fn len(&self) -> usize {
        if self.typed_mode {
            self.typed_len
        } else {
            self.keys.len()
        }
    }

    /// Whether the backend contains no retained keys.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        if self.typed_mode {
            self.typed_len == 0
        } else {
            self.keys.is_empty()
        }
    }

    /// Create an in-memory backend with an admitted dense index domain.
    pub fn dense(domain_size: usize) -> Result<Self, ExactKeyAccessError> {
        Ok(Self {
            keys: Vec::new(),
            index: ExactKeyIndex::dense(domain_size).map_err(index_access_error)?,
            typed_len: 0,
            typed_mode: false,
        })
    }

    /// Allocated backend bytes, including spare capacity.
    #[must_use]
    pub fn retained_capacity_bytes(&self) -> usize {
        self.keys
            .capacity()
            .saturating_mul(std::mem::size_of::<K>())
            .saturating_add(self.index.retained_capacity_bytes())
    }

    /// Current primary index capacity.
    #[must_use]
    pub fn index_capacity(&self) -> usize {
        self.index.capacity()
    }

    /// Whether the primary index uses a dense finite domain.
    #[must_use]
    pub const fn is_dense(&self) -> bool {
        self.index.is_dense()
    }

    /// Borrow a retained key by its C2 handle.
    #[must_use]
    pub fn key_at(&self, handle: usize) -> Option<&K> {
        self.keys.get(handle)
    }

    fn byte_key_at(keys: &[K], handle: usize) -> Option<&K> {
        if handle & TYPED_INDEX_HANDLE != 0 {
            return None;
        }
        keys.get(handle)
    }

    /// Look up a borrowed projection of a byte-domain key.
    pub fn lookup_by<Q: ExactKeyFingerprint + ?Sized, E>(
        &self,
        query: &Q,
        matches: impl FnMut(&K, &Q) -> Result<bool, E>,
    ) -> Result<Option<usize>, E>
    where
        K: ExactKeyFingerprint,
    {
        self.index.get_by(
            query,
            |handle| Self::byte_key_at(&self.keys, handle),
            matches,
        )
    }

    /// Insert one byte-domain key under its borrowed projection.
    pub fn insert_by<Q: ExactKeyFingerprint + ?Sized, E>(
        &mut self,
        query: &Q,
        key: K,
        handle: usize,
        matches: impl FnMut(&K, &Q) -> Result<bool, E>,
    ) -> Result<bool, ExactKeyIndexInsertError<E>>
    where
        K: ExactKeyFingerprint,
    {
        if handle != self.keys.len() || handle >= TYPED_INDEX_HANDLE {
            return Err(ExactKeyIndexInsertError::Index(
                ExactKeyIndexError::InvalidDomain,
            ));
        }
        self.keys.try_reserve(1).map_err(|_| {
            ExactKeyIndexInsertError::Index(ExactKeyIndexError::Allocation {
                requested_bytes: std::mem::size_of::<K>(),
            })
        })?;
        let keys = &self.keys;
        let inserted = self.index.try_insert_by(
            query,
            handle,
            |index| Self::byte_key_at(keys, index),
            matches,
        )?;
        if inserted {
            self.keys.push(key);
        }
        Ok(inserted)
    }

    /// Clear key storage and index while retaining their capacities.
    pub fn clear(&mut self) {
        self.keys.clear();
        self.index.clear();
        self.typed_len = 0;
        self.typed_mode = false;
    }
}

#[derive(Clone, Copy)]
struct ViewFingerprint(u64);

impl ExactKeyFingerprint for ViewFingerprint {
    fn exact_key_fingerprint(&self) -> u64 {
        self.0
    }
}

impl<K: ExactKeyView + ExactKeyFingerprint> ExactKeyBackend<K> for MemoryBackend<K> {
    fn len(&self) -> usize {
        MemoryBackend::len(self)
    }

    fn index_capacity(&self) -> usize {
        self.index.capacity()
    }

    fn lookup<Q: ExactKeyView + ?Sized>(
        &self,
        query: &Q,
    ) -> Result<Option<usize>, ExactKeyAccessError> {
        if self.typed_mode {
            return Err(ExactKeyAccessError::KeyMismatch);
        }
        let fingerprint = ViewFingerprint(exact_key_view_fingerprint(query)?);
        self.index.get_by(
            &fingerprint,
            |handle| Self::byte_key_at(&self.keys, handle),
            |stored, _| exact_key_views_equal(stored, query),
        )
    }

    fn lookup_by<E>(
        &self,
        fingerprint: u64,
        mut equals_retained: impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<Option<usize>, ExactKeyProbeError<E>> {
        let retained_fingerprint =
            |handle| (handle & TYPED_INDEX_HANDLE != 0).then_some(fingerprint);
        self.index
            .get_by_handle(fingerprint, retained_fingerprint, |handle| {
                if handle & TYPED_INDEX_HANDLE != 0 {
                    equals_retained(handle & !TYPED_INDEX_HANDLE)
                } else {
                    Ok(false)
                }
            })
            .map(|found| found.map(|handle| handle & !TYPED_INDEX_HANDLE))
            .map_err(ExactKeyProbeError::Comparison)
    }

    fn reserve_insert(&mut self, additional: usize) -> Result<(), ExactKeyAccessError> {
        if self.typed_mode {
            return Err(ExactKeyAccessError::KeyMismatch);
        }
        let requested_bytes = self
            .keys
            .len()
            .checked_add(additional)
            .and_then(|count| count.checked_mul(std::mem::size_of::<K>()))
            .ok_or(ExactKeyAccessError::Allocation {
                requested_bytes: usize::MAX,
            })?;
        self.keys
            .try_reserve(additional)
            .map_err(|_| ExactKeyAccessError::Allocation { requested_bytes })?;
        if !self.index.is_dense() {
            self.index
                .reserve_sparse_entries(additional)
                .map_err(index_access_error)?;
        }
        Ok(())
    }

    fn insert(&mut self, key: K, handle: usize) -> Result<(), ExactKeyAccessError> {
        if self.typed_mode || handle != self.keys.len() || handle >= TYPED_INDEX_HANDLE {
            return Err(ExactKeyAccessError::KeyMismatch);
        }
        self.reserve_insert(1)?;
        let fingerprint = ViewFingerprint(exact_key_view_fingerprint(&key)?);
        if ExactKeyView::exact_key_fingerprint(&key)? != fingerprint.0 {
            return Err(ExactKeyAccessError::KeyMismatch);
        }
        let keys = &self.keys;
        if !self
            .index
            .try_insert_by(
                &fingerprint,
                handle,
                |held| Self::byte_key_at(keys, held),
                |stored, _| exact_key_views_equal(stored, &key),
            )
            .map_err(|error| match error {
                ExactKeyIndexInsertError::Index(error) => index_access_error(error),
                ExactKeyIndexInsertError::Projection(error) => error,
            })?
        {
            return Err(ExactKeyAccessError::KeyMismatch);
        }
        self.keys.push(key);
        Ok(())
    }

    fn insert_by_fingerprint(
        &mut self,
        key: K,
        fingerprint: u64,
        handle: usize,
    ) -> Result<(), ExactKeyAccessError> {
        if self.typed_mode
            || handle != self.keys.len()
            || handle >= TYPED_INDEX_HANDLE
            || ExactKeyFingerprint::exact_key_fingerprint(&key) != fingerprint
        {
            return Err(ExactKeyAccessError::KeyMismatch);
        }
        self.reserve_insert(1)?;
        match self.index.try_insert_by(
            &fingerprint,
            handle | TYPED_INDEX_HANDLE,
            |_| None::<&ViewFingerprint>,
            |_, _| Ok::<_, Infallible>(false),
        ) {
            Ok(true) => {
                self.keys.push(key);
                Ok(())
            }
            Ok(false) => Err(ExactKeyAccessError::KeyMismatch),
            Err(ExactKeyIndexInsertError::Index(error)) => Err(index_access_error(error)),
            Err(ExactKeyIndexInsertError::Projection(never)) => match never {},
        }
    }

    fn visit_key<V>(&self, handle: usize, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        let key = self
            .keys
            .get(handle)
            .ok_or(ExactKeyAccessError::UnknownHandle)?;
        key.visit_chunks(visitor)
    }

    fn retained_capacity_bytes(&self) -> usize {
        self.retained_capacity_bytes()
    }
}

impl<K> TypedExactKeyBackend<K> for MemoryBackend<K> {
    fn typed_len(&self) -> usize {
        self.typed_len
    }

    fn lookup_by_fingerprint(
        &self,
        fingerprint: u64,
        equals_retained: &mut dyn FnMut(usize) -> bool,
    ) -> Result<Option<usize>, ExactKeyAccessError> {
        self.index
            .get_by_handle(
                fingerprint,
                |handle| (handle & TYPED_INDEX_HANDLE != 0).then_some(fingerprint),
                |handle| {
                    Ok::<_, Infallible>(
                        handle & TYPED_INDEX_HANDLE != 0
                            && equals_retained(handle & !TYPED_INDEX_HANDLE),
                    )
                },
            )
            .map(|found| found.map(|handle| handle & !TYPED_INDEX_HANDLE))
            .map_err(|never| match never {})
    }

    fn reserve_typed_insert(&mut self, fingerprint: u64) -> Result<(), ExactKeyAccessError> {
        if !self.typed_mode && !self.keys.is_empty() {
            return Err(ExactKeyAccessError::KeyMismatch);
        }
        self.index
            .reserve_fingerprint_insert(fingerprint)
            .map_err(index_access_error)?;
        self.typed_mode = true;
        Ok(())
    }

    fn insert_by_fingerprint(
        &mut self,
        fingerprint: u64,
        handle: usize,
    ) -> Result<(), ExactKeyAccessError> {
        if !self.typed_mode || handle != self.typed_len || handle >= TYPED_INDEX_HANDLE {
            return Err(ExactKeyAccessError::KeyMismatch);
        }
        let next_len = self
            .typed_len
            .checked_add(1)
            .ok_or(ExactKeyAccessError::KeyMismatch)?;
        match self.index.try_insert_by(
            &fingerprint,
            handle | TYPED_INDEX_HANDLE,
            |_| None::<&ViewFingerprint>,
            |_, _| Ok::<_, Infallible>(false),
        ) {
            Ok(true) => {
                self.typed_len = next_len;
                Ok(())
            }
            Ok(false) => Err(ExactKeyAccessError::KeyMismatch),
            Err(ExactKeyIndexInsertError::Index(error)) => Err(index_access_error(error)),
            Err(ExactKeyIndexInsertError::Projection(never)) => match never {},
        }
    }
}

fn index_access_error(error: ExactKeyIndexError) -> ExactKeyAccessError {
    match error {
        ExactKeyIndexError::Allocation { requested_bytes } => {
            ExactKeyAccessError::Allocation { requested_bytes }
        }
        ExactKeyIndexError::InvalidDomain => ExactKeyAccessError::KeyMismatch,
    }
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
        ExactKeyFingerprint::exact_key_fingerprint(self.as_slice())
    }
}

impl ExactKeyFingerprint for Box<[u8]> {
    fn exact_key_fingerprint(&self) -> u64 {
        ExactKeyFingerprint::exact_key_fingerprint(self.as_ref())
    }
}

impl<const N: usize> ExactKeyFingerprint for [u8; N] {
    fn exact_key_fingerprint(&self) -> u64 {
        ExactKeyFingerprint::exact_key_fingerprint(self.as_slice())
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
    /// Size of one occupied exact-index entry, excluding its empty marker.
    #[must_use]
    pub const fn index_entry_size_bytes() -> usize {
        StateKeyIndex::<std::collections::hash_map::RandomState>::index_entry_size_bytes()
    }

    /// Size of one allocated exact-index slot, including its empty marker.
    #[must_use]
    pub const fn slot_entry_size_bytes() -> usize {
        StateKeyIndex::<std::collections::hash_map::RandomState>::slot_entry_size_bytes()
    }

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

    /// Reserve the collision bucket needed for one fingerprint before a
    /// typed payload is staged. This keeps dense-index publication infallible.
    pub fn reserve_fingerprint_insert(
        &mut self,
        fingerprint: u64,
    ) -> Result<(), ExactKeyIndexError> {
        let ExactKeyIndexBackend::Dense { slots, overflow } = &mut self.backend else {
            return self.reserve_sparse_entries(1);
        };
        let slot = dense_slot(fingerprint, slots.len()).ok_or(ExactKeyIndexError::InvalidDomain)?;
        if slots[slot] == 0 {
            return Ok(());
        }
        let key = Fingerprint(fingerprint);
        if let Some(bucket) = overflow.get_mut(&key) {
            bucket
                .try_reserve(1)
                .map_err(|_| ExactKeyIndexError::Allocation {
                    requested_bytes: bucket
                        .len()
                        .saturating_add(1)
                        .saturating_mul(std::mem::size_of::<usize>()),
                })?;
            return Ok(());
        }
        overflow
            .try_reserve(1)
            .map_err(|_| ExactKeyIndexError::Allocation {
                requested_bytes: overflow
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<(Fingerprint, Vec<usize>)>()),
            })?;
        let mut bucket = Vec::new();
        bucket
            .try_reserve_exact(1)
            .map_err(|_| ExactKeyIndexError::Allocation {
                requested_bytes: std::mem::size_of::<usize>(),
            })?;
        overflow.insert(key, bucket);
        Ok(())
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
        self.get_by_handle(
            query.exact_key_fingerprint(),
            |handle| key_at(handle).map(ExactKeyFingerprint::exact_key_fingerprint),
            |handle| key_at(handle).map_or(Ok(false), |stored| matches(stored, query)),
        )
    }

    /// Probe the existing index by its held fingerprint and lend candidates
    /// to a comparator that owns the complete identity behind each handle.
    pub fn get_by_handle<E>(
        &self,
        fingerprint: u64,
        retained_fingerprint: impl Fn(usize) -> Option<u64>,
        mut matches: impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<Option<usize>, E> {
        match &self.backend {
            ExactKeyIndexBackend::Sparse(index) => {
                let mut projection_error = None;
                let found = index.get_by(&Fingerprint(fingerprint), |handle, _| {
                    match matches(handle) {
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
                let Some(slot) = dense_slot(fingerprint, slots.len()) else {
                    return Ok(None);
                };
                let slot_entry = slots.get(slot).copied().filter(|handle| *handle != 0);
                if let Some(index) = slot_entry.map(|handle| handle - 1) {
                    if retained_fingerprint(index) == Some(fingerprint) && matches(index)? {
                        return Ok(Some(index));
                    }
                }
                for index in overflow
                    .get(&Fingerprint(fingerprint))
                    .into_iter()
                    .flat_map(|bucket| bucket.iter().copied())
                {
                    if retained_fingerprint(index) == Some(fingerprint) && matches(index)? {
                        return Ok(Some(index));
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
    use super::{
        ExactKeyAccessError, ExactKeyBackend, ExactKeyFingerprintBuilder, ExactKeyView,
        MemoryBackend, TypedExactKeyBackend,
    };

    struct SplitKey<'a>(&'a [&'a [u8]]);

    impl ExactKeyView for SplitKey<'_> {
        fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
        where
            V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
        {
            for chunk in self.0 {
                visitor(chunk)?;
            }
            Ok(())
        }

        fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
            self.0.iter().try_fold(0_u64, |length, chunk| {
                length
                    .checked_add(u64::try_from(chunk.len()).map_err(|_| ExactKeyAccessError::Read)?)
                    .ok_or(ExactKeyAccessError::Read)
            })
        }
    }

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

    #[test]
    fn memory_backend_reads_chunked_keys_without_materializing_the_query() {
        let mut backend = MemoryBackend::<Vec<u8>>::new();
        backend.insert(b"canonical key".to_vec(), 0).unwrap();
        let chunks: &[&[u8]] = &[b"canonical", b" ", b"key"];
        let query = SplitKey(chunks);

        assert_eq!(backend.lookup(&query).unwrap(), Some(0));
        assert!(super::exact_key_views_equal(backend.key_at(0).unwrap(), &query).unwrap());
        assert_eq!(backend.lookup(&b"canonical ke"[..]).unwrap(), None);
    }

    #[test]
    fn typed_memory_backend_resolves_fingerprint_collisions_by_external_equality() {
        let mut backend = MemoryBackend::<Vec<u8>>::new();
        for handle in 0..80 {
            backend.reserve_typed_insert(29).unwrap();
            TypedExactKeyBackend::insert_by_fingerprint(&mut backend, 29, handle).unwrap();
        }
        assert_eq!(
            backend
                .lookup_by_fingerprint(29, &mut |handle| handle == 63)
                .unwrap(),
            Some(63)
        );
        assert_eq!(
            backend
                .lookup_by_fingerprint(29, &mut |handle| handle == 99)
                .unwrap(),
            None
        );
        assert_eq!(
            backend.lookup_by_fingerprint(30, &mut |_| true).unwrap(),
            None
        );
        assert_eq!(backend.len(), 80);
    }
}

fn dense_slot(fingerprint: u64, domain_size: usize) -> Option<usize> {
    (domain_size != 0)
        .then(|| usize::try_from(fingerprint % u64::try_from(domain_size).ok()?).ok())
        .flatten()
}
