// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private per-run storage for model-check frontier and seen-set spill files.

use ix_trace_rs::implements;
#[cfg(test)]
use std::cell::Cell;
use std::collections::VecDeque;
use std::convert::Infallible;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::mem::size_of;
use std::os::unix::fs::FileExt;
#[cfg(feature = "test-support")]
use std::path::Path;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};

use fsl_eval::simulation::StateKey;
use fsl_eval_kernel::exact_key_index::{
    exact_key_view_fingerprint, exact_key_views_equal, ExactKeyAccessError, ExactKeyFingerprint,
    ExactKeyFingerprintBuilder, ExactKeyIndex, ExactKeyIndexError, ExactKeyIndexInsertError,
    ExactKeyProbeError, ExactKeyView, TypedExactKeyBackend,
};

mod journal;
mod resident;
mod roots;
#[cfg(test)]
mod tests;
pub use journal::Journal;
pub use resident::{Reservation, Resident};

// Separator, prefix, 32 hexadecimal time digits, dash and 16 id digits.
const DIRECTORY_BYTES: usize = 1 + "fsl-model-check-".len() + 32 + 1 + 16;
const SEGMENT_BYTES: usize = 1 + "frontier-".len() + 16 + ".bin".len();
const SEEN_KEY_SMALL_IO_BYTES: usize = 32;
const SEEN_KEY_LARGE_IO_BYTES: usize = 4 * 1024;

#[cfg(feature = "test-support")]
thread_local! {
    static NEXT_FAILURE: std::cell::RefCell<Option<(&'static str, &'static str)>> = const {
        std::cell::RefCell::new(None)
    };
    static SCRATCH_REMOVAL_OBSERVER: std::cell::Cell<Option<fn(&'static str, &Path)>> = const {
        std::cell::Cell::new(None)
    };
}

static NEXT_SCRATCH_ID: AtomicU64 = AtomicU64::new(0);

/// A storage failure safe to include in a model-check refusal.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("model-check spill {store} {operation} failed: {category} (segment {segment:?})")]
pub struct SpillStorageError {
    /// The frontier or seen set.
    pub store: &'static str,
    /// The failing storage operation.
    pub operation: &'static str,
    /// Stable, path-free category for the operating-system error.
    pub category: &'static str,
    /// The segment, when the operation targets one.
    pub segment: Option<u64>,
    /// Requested resident bytes when the failure was a memory reservation.
    pub requested_bytes: Option<u64>,
}

/// A private directory whose lifetime belongs to one model-check run.
#[derive(Debug)]
pub struct Scratch {
    path: PathBuf,
    store: &'static str,
    removed: bool,
}

/// Exact model keys retained by spill-mode nodes through stable file offsets.
#[derive(Debug)]
pub struct StateKeyStore {
    file: Arc<File>,
}

const STATE_KEY_SEGMENT: u64 = u64::MAX;

/// A breadth-first FIFO. With a ceiling the first handle goes straight to disk.
#[derive(Debug)]
pub struct Frontier {
    memory: VecDeque<usize>,
    segment: Option<File>,
    read_offset: u64,
    pending: u64,
    written: u64,
    memory_ceiling_bytes: Option<u64>,
}

/// A fully staged frontier append. Committing it performs no I/O or growth.
#[derive(Debug)]
pub struct PreparedFrontierPush {
    handle: usize,
    written: Option<u64>,
    pending: u64,
}

/// An exact or fingerprint identity index with one in-memory or disk strategy.
#[derive(Debug)]
pub struct SeenSet {
    memory: MemorySeenSet,
    key_segment: Option<Arc<File>>,
    key_segment_writer: Option<File>,
    handle_segment: Option<File>,
    index_segment: Option<File>,
    slots: u64,
    next_index_segment: u64,
    entries: u64,
    poisoned: Option<SpillStorageError>,
    large_range_windows: bool,
    #[cfg(feature = "test-support")]
    fingerprint_override: Option<u64>,
    #[cfg(test)]
    diagnostics: Cell<SeenDiagnostics>,
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
struct SeenDiagnostics {
    hash_calls: u64,
    hash_bytes: u64,
    journal_chunk_reads: u64,
    lookup_index_probes: u64,
    insert_index_probes: u64,
}

/// Backend adapter that gives the C2 store one exact membership/read owner
/// over the existing in-memory or spill-backed seen index.
#[derive(Debug)]
pub struct SeenSetBackend<K> {
    seen: SeenSet,
    scratch: Option<Scratch>,
    memory_ceiling_bytes: Option<u64>,
    key: std::marker::PhantomData<fn() -> K>,
}

impl<K> SeenSetBackend<K> {
    /// Create one backend, spilling on its first insertion when a ceiling is
    /// supplied.
    #[must_use]
    pub fn new(memory_ceiling_bytes: Option<u64>) -> Self {
        Self {
            seen: SeenSet::new_for_ceiling(memory_ceiling_bytes),
            scratch: None,
            memory_ceiling_bytes,
            key: std::marker::PhantomData,
        }
    }

    /// Take ownership of one already-populated root index without copying it.
    /// The C2 store becomes the sole owner of its membership history.
    pub fn from_seen(
        mut seen: SeenSet,
        scratch: Option<Scratch>,
        memory_ceiling_bytes: Option<u64>,
    ) -> Self {
        seen.select_range_window(memory_ceiling_bytes);
        Self {
            seen,
            scratch,
            memory_ceiling_bytes,
            key: std::marker::PhantomData,
        }
    }

    /// Close and remove any private spill directory.
    pub fn close(&mut self) -> Result<(), SpillStorageError> {
        let seen = self.seen.close();
        let scratch = self.scratch.as_mut().map_or(Ok(()), Scratch::remove);
        seen.and(scratch)
    }
}

impl<K> TypedExactKeyBackend<K> for SeenSetBackend<K> {
    fn typed_len(&self) -> usize {
        self.seen.len()
    }

    fn lookup_by_fingerprint(
        &self,
        fingerprint: u64,
        equals_retained: &mut dyn FnMut(usize) -> bool,
    ) -> Result<Option<usize>, ExactKeyAccessError> {
        self.seen
            .lookup_by(fingerprint, |index| {
                Ok::<_, Infallible>(equals_retained(index))
            })
            .map_err(spill_access_error)?
            .map_err(|never| match never {})
    }

    fn reserve_typed_insert(&mut self, _fingerprint: u64) -> Result<(), ExactKeyAccessError> {
        self.seen
            .reserve_typed_insert(self.memory_ceiling_bytes, &mut self.scratch)
            .map_err(spill_access_error)
    }

    fn insert_by_fingerprint(
        &mut self,
        fingerprint: u64,
        handle: usize,
    ) -> Result<(), ExactKeyAccessError> {
        if handle != self.seen.len() {
            return Err(ExactKeyAccessError::KeyMismatch);
        }
        self.seen
            .insert_by_fingerprint(
                &[],
                fingerprint,
                handle,
                self.memory_ceiling_bytes,
                &mut self.scratch,
            )
            .map_err(spill_access_error)
    }
}

impl<K: AsRef<[u8]>> fsl_eval_kernel::exact_key_index::ExactKeyBackend<K> for SeenSetBackend<K> {
    fn len(&self) -> usize {
        self.seen.len()
    }

    fn lookup<Q: ExactKeyView + ?Sized>(
        &self,
        query: &Q,
    ) -> Result<Option<usize>, ExactKeyAccessError> {
        // SeenSet lookup mutates only file cursors, so the backend can expose
        // an immutable lookup boundary through its internally owned handles.
        self.seen.get_view(query).map_err(spill_access_error)
    }

    fn lookup_by<E>(
        &self,
        fingerprint: u64,
        equals_retained: impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<Option<usize>, ExactKeyProbeError<E>> {
        self.seen
            .lookup_by(fingerprint, equals_retained)
            .map_err(|error| ExactKeyProbeError::Access(spill_access_error(error)))?
            .map_err(ExactKeyProbeError::Comparison)
    }

    fn reserve_insert(&mut self, _additional: usize) -> Result<(), ExactKeyAccessError> {
        Ok(())
    }

    fn insert(&mut self, key: K, handle: usize) -> Result<(), ExactKeyAccessError> {
        if handle != self.seen.len() {
            return Err(ExactKeyAccessError::KeyMismatch);
        }
        self.seen
            .insert(
                key.as_ref(),
                handle,
                self.memory_ceiling_bytes,
                &mut self.scratch,
            )
            .map_err(spill_access_error)
    }

    fn insert_by_fingerprint(
        &mut self,
        key: K,
        fingerprint: u64,
        handle: usize,
    ) -> Result<(), ExactKeyAccessError>
    where
        K: ExactKeyFingerprint,
    {
        if handle != self.seen.len() || key.exact_key_fingerprint() != fingerprint {
            return Err(ExactKeyAccessError::KeyMismatch);
        }
        self.seen
            .insert_by_fingerprint(
                key.as_ref(),
                fingerprint,
                handle,
                self.memory_ceiling_bytes,
                &mut self.scratch,
            )
            .map_err(spill_access_error)
    }

    fn visit_key<V>(&self, handle: usize, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        self.seen
            .with_key(handle, |view| view.visit_chunks(visitor))
            .map_err(spill_access_error)?
    }

    fn retained_file_range(
        &self,
        handle: usize,
    ) -> Result<Option<(Arc<File>, u64, usize)>, ExactKeyAccessError> {
        self.seen
            .retained_file_range(handle)
            .map_err(spill_access_error)
    }

    fn index_capacity(&self) -> usize {
        self.seen.index_capacity()
    }

    fn retained_capacity_bytes(&self) -> usize {
        self.seen.retained_capacity_bytes()
    }

    fn close(&mut self) -> Result<(), ExactKeyAccessError> {
        SeenSetBackend::close(self).map_err(spill_access_error)
    }
}

fn spill_access_error(error: SpillStorageError) -> ExactKeyAccessError {
    ExactKeyAccessError::Storage(fsl_eval_kernel::exact_key_index::ExactKeyStorageFailure {
        store: error.store,
        operation: error.operation,
        category: error.category,
        segment: error.segment,
        requested_bytes: error.requested_bytes,
    })
}

#[cfg(feature = "capacity-measure")]
impl Drop for Frontier {
    fn drop(&mut self) {
        crate::measurement_support::record_spill_collection_capacity(
            "frontier",
            usize_bytes(self.memory.capacity(), std::mem::size_of::<usize>()),
        );
    }
}

#[cfg(feature = "capacity-measure")]
impl Drop for SeenSet {
    fn drop(&mut self) {
        crate::measurement_support::record_spill_collection_capacity(
            "seen-set",
            u64::try_from(self.memory.index.retained_capacity_bytes())
                .unwrap_or(u64::MAX)
                .saturating_add(usize_bytes(
                    self.memory.ranges.capacity(),
                    size_of::<MemorySeenKey>(),
                ))
                .saturating_add(usize_bytes(self.memory.keys.capacity(), 1)),
        );
    }
}

#[cfg(feature = "capacity-measure")]
fn usize_bytes(capacity: usize, element_size: usize) -> u64 {
    u64::try_from(capacity)
        .unwrap_or(u64::MAX)
        .saturating_mul(u64::try_from(element_size).unwrap_or(u64::MAX))
}

const INITIAL_SEEN_SLOTS: u64 = 64;
const SEEN_SLOT_BYTES: u64 = 32;

// The resident arena fits in isize and the spill segment fits in i64. Use the
// spare high bit of the existing length field to tag metadata-only entries.
const MEMORY_TYPED_KEY: usize = 1 << (usize::BITS - 1);
const SPILL_TYPED_KEY: u64 = 1 << (u64::BITS - 1);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExactKeyDomain {
    Bytes,
    Typed,
}

#[derive(Clone, Copy, Debug)]
struct MemorySeenKey {
    offset: usize,
    /// Byte length with the key domain in the high bit.
    len: usize,
    index: usize,
    fingerprint: u64,
}

impl MemorySeenKey {
    fn byte_len(&self) -> usize {
        self.len & !MEMORY_TYPED_KEY
    }

    fn domain(&self) -> ExactKeyDomain {
        if self.len & MEMORY_TYPED_KEY == 0 {
            ExactKeyDomain::Bytes
        } else {
            ExactKeyDomain::Typed
        }
    }
}

#[derive(Clone, Copy)]
struct MemoryQuery<'a> {
    bytes: &'a [u8],
    fingerprint: u64,
}

impl<'a> MemoryQuery<'a> {
    fn new(bytes: &'a [u8], fingerprint_override: Option<u64>) -> Self {
        Self {
            bytes,
            fingerprint: fingerprint_override
                .unwrap_or_else(|| ExactKeyFingerprint::exact_key_fingerprint(bytes)),
        }
    }
}

impl ExactKeyFingerprint for MemoryQuery<'_> {
    fn exact_key_fingerprint(&self) -> u64 {
        self.fingerprint
    }
}

struct MemoryViewQuery<'a, Q: ?Sized> {
    view: &'a Q,
    fingerprint: u64,
}

impl<Q: ?Sized> ExactKeyFingerprint for MemoryViewQuery<'_, Q> {
    fn exact_key_fingerprint(&self) -> u64 {
        self.fingerprint
    }
}

impl ExactKeyFingerprint for MemorySeenKey {
    fn exact_key_fingerprint(&self) -> u64 {
        self.fingerprint
    }
}

/// Exact in-memory identities use the shared handle index, a compact range
/// table and one byte arena. Their retained capacities are measurable at
/// collection growth without charging each `Vec<u8>` key separately.
#[derive(Debug, Default)]
struct MemorySeenSet {
    index: ExactKeyIndex,
    ranges: Vec<MemorySeenKey>,
    keys: Vec<u8>,
    #[cfg(feature = "test-support")]
    fingerprint_override: Option<u64>,
}

#[derive(Clone, Copy, Debug)]
enum MemoryReserveFailure {
    Limit,
    Allocation(u64),
    Capacity,
}

impl MemorySeenSet {
    fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }

    fn clear(&mut self) {
        self.index.clear();
        self.ranges.clear();
        self.keys.clear();
    }

    fn fingerprint_override(&self) -> Option<u64> {
        #[cfg(feature = "test-support")]
        {
            self.fingerprint_override
        }
        #[cfg(not(feature = "test-support"))]
        {
            None
        }
    }

    #[cfg(feature = "test-support")]
    fn capacity(&self) -> usize {
        self.index
            .capacity()
            .saturating_add(self.ranges.capacity())
            .saturating_add(self.keys.capacity())
    }

    fn get(&self, identity: &[u8]) -> Option<usize> {
        let query = MemoryQuery::new(identity, self.fingerprint_override());
        let handle = match self.index.get_by(
            &query,
            |handle| self.ranges.get(handle),
            |stored, query| {
                Ok::<_, Infallible>(
                    stored.fingerprint == query.fingerprint
                        && memory_key_matches(&self.keys, stored, query),
                )
            },
        ) {
            Ok(handle) => handle?,
            Err(never) => match never {},
        };
        self.ranges.get(handle).map(|range| range.index)
    }

    fn get_view<Q: ExactKeyView + ?Sized>(
        &self,
        view: &Q,
    ) -> Result<Option<usize>, ExactKeyAccessError> {
        let query = MemoryViewQuery {
            view,
            fingerprint: self
                .fingerprint_override()
                .unwrap_or(exact_key_view_fingerprint(view)?),
        };
        let handle = self.index.get_by(
            &query,
            |handle| self.ranges.get(handle),
            |stored, query| {
                if stored.domain() != ExactKeyDomain::Bytes
                    || stored.fingerprint != query.fingerprint
                {
                    return Ok(false);
                }
                let Some(end) = stored.offset.checked_add(stored.byte_len()) else {
                    return Err(ExactKeyAccessError::Read);
                };
                let bytes = self
                    .keys
                    .get(stored.offset..end)
                    .ok_or(ExactKeyAccessError::Read)?;
                exact_key_views_equal(&bytes, query.view)
            },
        )?;
        match handle {
            Some(handle) => self
                .ranges
                .get(handle)
                .map(|range| Some(range.index))
                .ok_or(ExactKeyAccessError::Read),
            None => Ok(None),
        }
    }

    fn lookup_by<E>(
        &self,
        fingerprint: u64,
        mut equals_retained: impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<Option<usize>, E> {
        let retained_fingerprint =
            |handle: usize| self.ranges.get(handle).map(|range| range.fingerprint);
        self.index
            .get_by_handle(fingerprint, retained_fingerprint, |handle| {
                match self.ranges.get(handle) {
                    Some(range)
                        if range.domain() == ExactKeyDomain::Typed
                            && range.fingerprint == fingerprint =>
                    {
                        equals_retained(range.index)
                    }
                    _ => Ok(false),
                }
            })
    }

    fn find_slot(&self, identity: &[u8]) -> Option<usize> {
        let query = MemoryQuery::new(identity, self.fingerprint_override());
        match self.index.get_by(
            &query,
            |handle| self.ranges.get(handle),
            |stored, query| {
                Ok::<_, Infallible>(
                    stored.fingerprint == query.fingerprint
                        && memory_key_matches(&self.keys, stored, query),
                )
            },
        ) {
            Ok(handle) => handle,
            Err(never) => match never {},
        }
    }

    fn reserve_insert(
        &mut self,
        key_len: usize,
        resident: Option<&Resident>,
    ) -> Result<(), MemoryReserveFailure> {
        let next_index_capacity = self
            .index
            .planned_capacity_for(1)
            .ok_or(MemoryReserveFailure::Capacity)?;
        if next_index_capacity > self.index.capacity() {
            let indexed = self
                .ranges
                .len()
                .checked_add(1)
                .ok_or(MemoryReserveFailure::Capacity)?;
            let requested = self
                .index
                .planned_sparse_replacement_bytes(1)
                .and_then(|bytes| u64::try_from(bytes).ok())
                .ok_or(MemoryReserveFailure::Capacity)?;
            if resident.is_some_and(|owner| !owner.reserve_capacity(requested)) {
                return Err(MemoryReserveFailure::Limit);
            }
            let mut replacement = ExactKeyIndex::sparse();
            if replacement.reserve_sparse_entries(indexed).is_err() {
                if let Some(owner) = resident {
                    owner.release_capacity(requested);
                }
                return Err(MemoryReserveFailure::Allocation(requested));
            }
            for (handle, range) in self.ranges.iter().enumerate() {
                if range
                    .offset
                    .checked_add(range.byte_len())
                    .and_then(|end| self.keys.get(range.offset..end))
                    .is_none()
                {
                    if let Some(owner) = resident {
                        owner.release_capacity(requested);
                    }
                    return Err(MemoryReserveFailure::Capacity);
                }
                // Each range already represents an admitted exact identity.
                let inserted = replacement.try_insert_by(
                    &range.fingerprint,
                    handle,
                    |_| None::<&MemorySeenKey>,
                    |_, _| Ok::<_, Infallible>(false),
                );
                match inserted {
                    Ok(true) => {}
                    Ok(false) => {
                        if let Some(owner) = resident {
                            owner.release_capacity(requested);
                        }
                        return Err(MemoryReserveFailure::Capacity);
                    }
                    Err(ExactKeyIndexInsertError::Projection(never)) => match never {},
                    Err(ExactKeyIndexInsertError::Index(ExactKeyIndexError::Allocation {
                        requested_bytes,
                    })) => {
                        if let Some(owner) = resident {
                            owner.release_capacity(requested);
                        }
                        return Err(MemoryReserveFailure::Allocation(
                            u64::try_from(requested_bytes).unwrap_or(u64::MAX),
                        ));
                    }
                    Err(ExactKeyIndexInsertError::Index(ExactKeyIndexError::InvalidDomain)) => {
                        if let Some(owner) = resident {
                            owner.release_capacity(requested);
                        }
                        return Err(MemoryReserveFailure::Capacity);
                    }
                }
            }
            let Ok(actual_bytes) = u64::try_from(replacement.retained_capacity_bytes()) else {
                if let Some(owner) = resident {
                    owner.release_capacity(requested);
                }
                return Err(MemoryReserveFailure::Capacity);
            };
            if actual_bytes > requested
                && resident.is_some_and(|owner| !owner.reserve_capacity(actual_bytes - requested))
            {
                if let Some(owner) = resident {
                    owner.release_capacity(requested);
                }
                return Err(MemoryReserveFailure::Limit);
            }
            if actual_bytes < requested {
                if let Some(owner) = resident {
                    owner.release_capacity(requested - actual_bytes);
                }
            }
            let Ok(old_bytes) = u64::try_from(self.index.retained_capacity_bytes()) else {
                if let Some(owner) = resident {
                    owner.release_capacity(actual_bytes);
                }
                return Err(MemoryReserveFailure::Capacity);
            };
            self.index = replacement;
            if let Some(owner) = resident {
                owner.release_capacity(old_bytes);
            }
        }

        let required_ranges = self
            .ranges
            .len()
            .checked_add(1)
            .ok_or(MemoryReserveFailure::Capacity)?;
        if required_ranges > self.ranges.capacity() {
            let target_capacity = required_ranges.max(self.ranges.capacity().saturating_mul(2));
            let requested = target_capacity
                .checked_mul(size_of::<MemorySeenKey>())
                .and_then(|bytes| u64::try_from(bytes).ok())
                .ok_or(MemoryReserveFailure::Capacity)?;
            let old_bytes = self
                .ranges
                .capacity()
                .checked_mul(size_of::<MemorySeenKey>())
                .and_then(|bytes| u64::try_from(bytes).ok())
                .ok_or(MemoryReserveFailure::Capacity)?;
            if resident.is_some_and(|owner| !owner.reserve_capacity(requested)) {
                return Err(MemoryReserveFailure::Limit);
            }
            let mut replacement = Vec::new();
            if replacement.try_reserve_exact(target_capacity).is_err() {
                if let Some(owner) = resident {
                    owner.release_capacity(requested);
                }
                return Err(MemoryReserveFailure::Allocation(requested));
            }
            replacement.extend_from_slice(&self.ranges);
            let Some(actual_bytes) = replacement
                .capacity()
                .checked_mul(size_of::<MemorySeenKey>())
                .and_then(|bytes| u64::try_from(bytes).ok())
            else {
                if let Some(owner) = resident {
                    owner.release_capacity(requested);
                }
                return Err(MemoryReserveFailure::Capacity);
            };
            if actual_bytes > requested
                && resident.is_some_and(|owner| !owner.reserve_capacity(actual_bytes - requested))
            {
                if let Some(owner) = resident {
                    owner.release_capacity(requested);
                }
                return Err(MemoryReserveFailure::Limit);
            }
            if actual_bytes < requested {
                if let Some(owner) = resident {
                    owner.release_capacity(requested - actual_bytes);
                }
            }
            self.ranges = replacement;
            if let Some(owner) = resident {
                owner.release_capacity(old_bytes);
            }
        }

        let required_keys = self
            .keys
            .len()
            .checked_add(key_len)
            .ok_or(MemoryReserveFailure::Capacity)?;
        if required_keys > self.keys.capacity() {
            let target_capacity = required_keys.max(self.keys.capacity().saturating_mul(2));
            let target_bytes =
                u64::try_from(target_capacity).map_err(|_| MemoryReserveFailure::Capacity)?;
            let old_bytes =
                u64::try_from(self.keys.capacity()).map_err(|_| MemoryReserveFailure::Capacity)?;
            if resident.is_some_and(|owner| !owner.reserve_capacity(target_bytes)) {
                return Err(MemoryReserveFailure::Limit);
            }

            let mut replacement = Vec::new();
            if replacement.try_reserve_exact(target_capacity).is_err() {
                if let Some(owner) = resident {
                    owner.release_capacity(target_bytes);
                }
                return Err(MemoryReserveFailure::Allocation(target_bytes));
            }
            replacement.extend_from_slice(&self.keys);
            let Ok(actual_bytes) = u64::try_from(replacement.capacity()) else {
                if let Some(owner) = resident {
                    owner.release_capacity(target_bytes);
                }
                return Err(MemoryReserveFailure::Capacity);
            };
            if actual_bytes > target_bytes
                && resident
                    .is_some_and(|owner| !owner.reserve_capacity(actual_bytes - target_bytes))
            {
                if let Some(owner) = resident {
                    owner.release_capacity(target_bytes);
                }
                return Err(MemoryReserveFailure::Limit);
            }
            if actual_bytes < target_bytes {
                if let Some(owner) = resident {
                    owner.release_capacity(target_bytes - actual_bytes);
                }
            }
            self.keys = replacement;
            if let Some(owner) = resident {
                owner.release_capacity(old_bytes);
            }
        }
        Ok(())
    }

    fn insert_reserved(
        &mut self,
        identity: &[u8],
        index: usize,
    ) -> Result<(), MemoryReserveFailure> {
        if let Some(handle) = self.find_slot(identity) {
            self.ranges
                .get_mut(handle)
                .ok_or(MemoryReserveFailure::Capacity)?
                .index = index;
            return Ok(());
        }
        let fingerprint = MemoryQuery::new(identity, self.fingerprint_override()).fingerprint;
        self.append_reserved(identity, fingerprint, index, ExactKeyDomain::Bytes)
    }

    fn append_reserved(
        &mut self,
        identity: &[u8],
        fingerprint: u64,
        index: usize,
        domain: ExactKeyDomain,
    ) -> Result<(), MemoryReserveFailure> {
        debug_assert!(self.keys.capacity().saturating_sub(self.keys.len()) >= identity.len());
        let offset = self.keys.len();
        let handle = self.ranges.len();
        let len_and_domain = match domain {
            ExactKeyDomain::Bytes => identity.len(),
            ExactKeyDomain::Typed => identity.len() | MEMORY_TYPED_KEY,
        };
        // The caller already performed the exact lookup for this identity.
        match self.index.try_insert_by(
            &fingerprint,
            handle,
            |_| None::<&MemorySeenKey>,
            |_, _| Ok::<_, Infallible>(false),
        ) {
            Ok(true) => {
                self.keys.extend_from_slice(identity);
                self.ranges.push(MemorySeenKey {
                    offset,
                    len: len_and_domain,
                    index,
                    fingerprint,
                });
                Ok(())
            }
            Ok(false) => Err(MemoryReserveFailure::Capacity),
            Err(ExactKeyIndexInsertError::Projection(never)) => match never {},
            Err(ExactKeyIndexInsertError::Index(ExactKeyIndexError::Allocation {
                requested_bytes,
            })) => Err(MemoryReserveFailure::Allocation(
                u64::try_from(requested_bytes).unwrap_or(u64::MAX),
            )),
            Err(ExactKeyIndexInsertError::Index(ExactKeyIndexError::InvalidDomain)) => {
                Err(MemoryReserveFailure::Capacity)
            }
        }
    }
}

fn memory_key_matches(keys: &[u8], stored: &MemorySeenKey, query: &MemoryQuery<'_>) -> bool {
    if stored.domain() != ExactKeyDomain::Bytes {
        return false;
    }
    let Some(end) = stored.offset.checked_add(stored.byte_len()) else {
        return false;
    };
    keys.get(stored.offset..end) == Some(query.bytes)
}

impl SeenSet {
    /// Start empty. A bounded search puts the first admitted identity on disk.
    pub fn new() -> Self {
        Self {
            memory: MemorySeenSet::default(),
            key_segment: None,
            key_segment_writer: None,
            handle_segment: None,
            index_segment: None,
            slots: 0,
            next_index_segment: 3,
            entries: 0,
            poisoned: None,
            large_range_windows: false,
            #[cfg(feature = "test-support")]
            fingerprint_override: None,
            #[cfg(test)]
            diagnostics: Cell::new(SeenDiagnostics::default()),
        }
    }

    /// Start with one admitted dense membership domain.
    ///
    /// This is a representation choice for finite indexed workloads. Exact
    /// key comparison still resolves collisions within a dense slot.
    pub fn with_dense_index(domain_size: usize) -> Result<Self, ExactKeyAccessError> {
        let index = ExactKeyIndex::dense(domain_size).map_err(|error| match error {
            ExactKeyIndexError::Allocation { requested_bytes } => {
                ExactKeyAccessError::Allocation { requested_bytes }
            }
            ExactKeyIndexError::InvalidDomain => ExactKeyAccessError::KeyMismatch,
        })?;
        Ok(Self {
            memory: MemorySeenSet {
                index,
                ..MemorySeenSet::default()
            },
            key_segment: None,
            key_segment_writer: None,
            handle_segment: None,
            index_segment: None,
            slots: 0,
            next_index_segment: 3,
            entries: 0,
            poisoned: None,
            large_range_windows: false,
            #[cfg(feature = "test-support")]
            fingerprint_override: None,
            #[cfg(test)]
            diagnostics: Cell::new(SeenDiagnostics::default()),
        })
    }

    fn new_for_ceiling(ceiling: Option<u64>) -> Self {
        let mut seen = Self::new();
        seen.select_range_window(ceiling);
        seen
    }

    fn select_range_window(&mut self, ceiling: Option<u64>) {
        self.large_range_windows =
            ceiling.is_some_and(|limit| limit >= Resident::optimized_minimum());
    }

    #[cfg(feature = "test-support")]
    pub fn with_test_fingerprint(fingerprint: u64) -> Self {
        let mut seen = Self::new();
        seen.fingerprint_override = Some(fingerprint.max(1));
        seen.memory.fingerprint_override = Some(fingerprint.max(1));
        seen
    }

    fn fingerprint_override(&self) -> Option<u64> {
        #[cfg(feature = "test-support")]
        {
            self.fingerprint_override
        }
        #[cfg(not(feature = "test-support"))]
        {
            None
        }
    }

    /// Find an exact key or fingerprint in memory or through the disk index.
    #[implements("FR-126-AC-34")]
    pub fn get(&self, identity: &[u8]) -> Result<Option<usize>, SpillStorageError> {
        self.lookup(Identity::<[u8]>::Bytes(identity))
    }

    /// Look up an exact logical key through an arbitrary borrowed chunk view.
    pub fn get_view<Q: ExactKeyView + ?Sized>(
        &self,
        view: &Q,
    ) -> Result<Option<usize>, SpillStorageError> {
        let len = view
            .exact_len()
            .map_err(|_| invalid_segment("seen-set", "read"))?;
        self.lookup(Identity::<Q>::View { view, len })
    }

    fn lookup_by<E>(
        &self,
        fingerprint: u64,
        mut equals_retained: impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<Result<Option<usize>, E>, SpillStorageError> {
        if let Some(error) = &self.poisoned {
            return Err(error.clone());
        }
        // Zero marks an empty disk slot. Equality resolves the additional collision.
        let fingerprint = self.fingerprint_override().unwrap_or(fingerprint.max(1));
        if let Some(index) = &self.index_segment {
            self.lookup_disk_by(index, fingerprint, ExactKeyDomain::Typed, |handle, _, _| {
                equals_retained(handle)
            })
        } else {
            Ok(self.memory.lookup_by(fingerprint, equals_retained))
        }
    }

    /// Prepare the shared memory or spill index for one typed fingerprint
    /// entry before the caller stages its retained C1 identity.
    fn reserve_typed_insert(
        &mut self,
        memory_ceiling_bytes: Option<u64>,
        scratch: &mut Option<Scratch>,
    ) -> Result<(), SpillStorageError> {
        if let Some(error) = &self.poisoned {
            return Err(error.clone());
        }
        self.select_range_window(memory_ceiling_bytes);
        if memory_ceiling_bytes.is_some() || self.key_segment.is_some() {
            if self.key_segment.is_none() {
                self.spill(scratch)?;
            }
            self.ensure_index_capacity(scratch)
        } else {
            self.memory
                .reserve_insert(0, None)
                .map_err(memory_reserve_error)
        }
    }

    /// Number of retained C2 handles.
    pub fn len(&self) -> usize {
        if self.key_segment.is_some() {
            usize::try_from(self.entries).unwrap_or(usize::MAX)
        } else {
            self.memory.ranges.len()
        }
    }

    /// Current primary index capacity, in memory slots or disk slots.
    pub fn index_capacity(&self) -> usize {
        if self.key_segment.is_some() {
            usize::try_from(self.slots).unwrap_or(usize::MAX)
        } else {
            self.memory.index.capacity()
        }
    }

    /// Resident exact-key and index capacity used by the in-memory strategy.
    pub fn retained_capacity_bytes(&self) -> usize {
        if self.key_segment.is_some() {
            0
        } else {
            self.memory
                .index
                .retained_capacity_bytes()
                .saturating_add(
                    self.memory
                        .ranges
                        .capacity()
                        .saturating_mul(size_of::<MemorySeenKey>()),
                )
                .saturating_add(self.memory.keys.capacity())
        }
    }

    /// Lend one exact retained key through an in-memory or spill-backed view.
    pub fn with_key<R>(
        &self,
        handle: usize,
        visit: impl FnOnce(SeenKeyView<'_>) -> R,
    ) -> Result<R, SpillStorageError> {
        if let Some(error) = &self.poisoned {
            return Err(error.clone());
        }
        if let Some(keys) = &self.key_segment {
            let handles = self
                .handle_segment
                .as_ref()
                .ok_or_else(|| invalid_segment("seen-set", "read"))?;
            let handle_offset = u64::try_from(handle)
                .ok()
                .and_then(|handle| handle.checked_mul(8))
                .ok_or_else(|| invalid_segment("seen-set", "read"))?;
            let mut encoded_offset = [0; 8];
            inject("seen-set", "read", Some(1))?;
            handles
                .read_exact_at(&mut encoded_offset, handle_offset)
                .map_err(|error| failure("seen-set", "read", error, Some(1)))?;
            let record_offset = u64::from_le_bytes(encoded_offset);
            let file_len = keys
                .metadata()
                .map_err(|error| failure("seen-set", "read", error, Some(0)))?
                .len();
            let mut header = [0_u8; 16];
            inject("seen-set", "read", Some(0))?;
            keys.read_exact_at(&mut header, record_offset)
                .map_err(|error| failure("seen-set", "read", error, Some(0)))?;
            let len = u64::from_le_bytes(header[..8].try_into().expect("8 bytes"));
            let found = u64::from_le_bytes(header[8..].try_into().expect("8 bytes"));
            let value_offset = record_offset
                .checked_add(16)
                .ok_or_else(|| invalid_segment("seen-set", "read"))?;
            let end = value_offset
                .checked_add(len)
                .ok_or_else(|| invalid_segment("seen-set", "read"))?;
            if end > file_len || usize::try_from(found).ok() != Some(handle) {
                return Err(invalid_segment("seen-set", "read"));
            }
            return Ok(visit(SeenKeyView::File(FileKeyView {
                file: keys,
                offset: value_offset,
                len,
            })));
        }
        let range = self
            .memory
            .ranges
            .iter()
            .find(|range| range.index == handle)
            .ok_or_else(|| invalid_segment("seen-set", "read"))?;
        let end = range
            .offset
            .checked_add(range.byte_len())
            .ok_or_else(|| invalid_segment("seen-set", "read"))?;
        let bytes = self
            .memory
            .keys
            .get(range.offset..end)
            .ok_or_else(|| invalid_segment("seen-set", "read"))?;
        Ok(visit(SeenKeyView::Memory(bytes)))
    }

    /// Share one existing spilled key range with a persistent StateKey view.
    /// The returned descriptor refers to the same C2 key segment; it does not
    /// copy key bytes or create a second spool.
    fn retained_file_range(
        &self,
        handle: usize,
    ) -> Result<Option<(Arc<File>, u64, usize)>, SpillStorageError> {
        let (Some(keys), Some(handles)) = (&self.key_segment, &self.handle_segment) else {
            return Ok(None);
        };
        let handle_offset = u64::try_from(handle)
            .ok()
            .and_then(|handle| handle.checked_mul(8))
            .ok_or_else(|| invalid_segment("seen-set", "read"))?;
        let mut encoded_offset = [0; 8];
        inject("seen-set", "read", Some(1))?;
        handles
            .read_exact_at(&mut encoded_offset, handle_offset)
            .map_err(|error| failure("seen-set", "read", error, Some(1)))?;
        let record_offset = u64::from_le_bytes(encoded_offset);
        let mut header = [0; 16];
        inject("seen-set", "read", Some(0))?;
        keys.read_exact_at(&mut header, record_offset)
            .map_err(|error| failure("seen-set", "read", error, Some(0)))?;
        let len = u64::from_le_bytes(header[..8].try_into().expect("eight bytes"));
        let len = usize::try_from(len).map_err(|_| invalid_segment("seen-set", "read"))?;
        let offset = record_offset
            .checked_add(16)
            .ok_or_else(|| invalid_segment("seen-set", "read"))?;
        let end = offset
            .checked_add(u64::try_from(len).map_err(|_| invalid_segment("seen-set", "read"))?)
            .ok_or_else(|| invalid_segment("seen-set", "read"))?;
        let file_len = keys
            .metadata()
            .map_err(|error| failure("seen-set", "read", error, Some(0)))?
            .len();
        if end > file_len {
            return Err(invalid_segment("seen-set", "read"));
        }
        Ok(Some((Arc::clone(keys), offset, len)))
    }

    /// Look up a variable-length identity without materializing the range.
    #[implements("FR-126-AC-34")]
    pub fn get_range(
        &mut self,
        journal: &Journal,
        offset: u64,
        len: u64,
    ) -> Result<Option<usize>, SpillStorageError> {
        journal.range(offset, len)?;
        self.lookup(Identity::<[u8]>::Range {
            journal,
            offset,
            len,
        })
    }

    fn lookup<Q: ExactKeyView + ?Sized>(
        &self,
        identity: Identity<'_, Q>,
    ) -> Result<Option<usize>, SpillStorageError> {
        if self.large_range_windows {
            self.lookup_with_window::<SEEN_KEY_LARGE_IO_BYTES, Q>(identity)
        } else {
            self.lookup_with_window::<SEEN_KEY_SMALL_IO_BYTES, Q>(identity)
        }
    }

    fn lookup_with_window<const WINDOW: usize, Q: ExactKeyView + ?Sized>(
        &self,
        identity: Identity<'_, Q>,
    ) -> Result<Option<usize>, SpillStorageError> {
        if let Some(error) = &self.poisoned {
            return Err(error.clone());
        }
        if let (Some(keys), Some(index)) = (&self.key_segment, &self.index_segment) {
            let hash = self
                .fingerprint_override()
                .unwrap_or(identity.hash::<WINDOW>(
                    #[cfg(test)]
                    &self.diagnostics,
                )?);
            return self.lookup_disk_by(index, hash, ExactKeyDomain::Bytes, |_, offset, len| {
                seen_key_matches::<WINDOW, Q>(
                    keys,
                    offset,
                    len,
                    &identity,
                    #[cfg(test)]
                    &self.diagnostics,
                )
            })?;
        }
        match identity {
            Identity::Bytes(bytes) => Ok(self.memory.get(bytes)),
            Identity::View { view, .. } => self
                .memory
                .get_view(view)
                .map_err(|_| invalid_segment("seen-set", "read")),
            Identity::Range { .. } if self.memory.is_empty() => Ok(None),
            Identity::Range { .. } => Err(invalid_segment("seen-set", "verify")),
        }
    }

    fn lookup_disk_by<E>(
        &self,
        index: &File,
        hash: u64,
        domain: ExactKeyDomain,
        mut equals_retained: impl FnMut(usize, u64, u64) -> Result<bool, E>,
    ) -> Result<Result<Option<usize>, E>, SpillStorageError> {
        let mut slot = hash % self.slots;
        for _ in 0..self.slots {
            #[cfg(test)]
            self.diagnostics.update(|mut counts| {
                counts.lookup_index_probes = counts.lookup_index_probes.saturating_add(1);
                counts
            });
            let record = read_seen_slot(index, slot, self.next_index_segment - 1)?;
            let stored_hash = u64::from_le_bytes(record[..8].try_into().expect("8 bytes"));
            if stored_hash == 0 {
                return Ok(Ok(None));
            }
            let len_and_domain = u64::from_le_bytes(record[24..32].try_into().expect("8 bytes"));
            let stored_domain = if len_and_domain & SPILL_TYPED_KEY == 0 {
                ExactKeyDomain::Bytes
            } else {
                ExactKeyDomain::Typed
            };
            if stored_hash == hash && stored_domain == domain {
                let offset = u64::from_le_bytes(record[8..16].try_into().expect("8 bytes"));
                let handle = u64::from_le_bytes(record[16..24].try_into().expect("8 bytes"));
                let len = len_and_domain & !SPILL_TYPED_KEY;
                let handle =
                    usize::try_from(handle).map_err(|_| invalid_segment("seen-set", "verify"))?;
                match equals_retained(handle, offset, len) {
                    Ok(true) => return Ok(Ok(Some(handle))),
                    Ok(false) => {}
                    Err(error) => return Ok(Err(error)),
                }
            }
            slot = (slot + 1) % self.slots;
        }
        Err(invalid_segment("seen-set", "verify"))
    }

    /// Store a new identity under the search's chosen strategy.
    #[implements("FR-126-AC-34")]
    pub fn insert(
        &mut self,
        identity: &[u8],
        index: usize,
        memory_ceiling_bytes: Option<u64>,
        scratch: &mut Option<Scratch>,
    ) -> Result<(), SpillStorageError> {
        if let Some(error) = &self.poisoned {
            return Err(error.clone());
        }
        self.select_range_window(memory_ceiling_bytes);
        if memory_ceiling_bytes.is_some() || self.key_segment.is_some() {
            self.store(Identity::<[u8]>::Bytes(identity), None, index, scratch)?;
        } else if self.memory.find_slot(identity).is_some() {
            self.memory
                .insert_reserved(identity, index)
                .map_err(memory_reserve_error)?;
        } else {
            self.memory
                .reserve_insert(identity.len(), None)
                .map_err(memory_reserve_error)?;
            self.memory
                .insert_reserved(identity, index)
                .map_err(memory_reserve_error)?;
        }
        Ok(())
    }

    fn insert_by_fingerprint(
        &mut self,
        identity: &[u8],
        fingerprint: u64,
        index: usize,
        memory_ceiling_bytes: Option<u64>,
        scratch: &mut Option<Scratch>,
    ) -> Result<(), SpillStorageError> {
        if let Some(error) = &self.poisoned {
            return Err(error.clone());
        }
        self.select_range_window(memory_ceiling_bytes);
        let fingerprint = self.fingerprint_override().unwrap_or(fingerprint.max(1));
        if memory_ceiling_bytes.is_some() || self.key_segment.is_some() {
            self.store(
                Identity::<[u8]>::Bytes(identity),
                Some(fingerprint),
                index,
                scratch,
            )
        } else {
            self.memory
                .reserve_insert(identity.len(), None)
                .map_err(memory_reserve_error)?;
            self.memory
                .append_reserved(identity, fingerprint, index, ExactKeyDomain::Typed)
                .map_err(memory_reserve_error)
        }
    }

    /// Reserve the in-memory index, range table and key arena before a retained
    /// product is admitted. Disk-backed sets need no resident capacity.
    pub fn reserve_memory_insert(
        &mut self,
        key_len: usize,
        resident: &Resident,
    ) -> Result<bool, u64> {
        if self.key_segment.is_some() {
            return Ok(true);
        }
        match self.memory.reserve_insert(key_len, Some(resident)) {
            Ok(()) => Ok(true),
            Err(MemoryReserveFailure::Limit) => Ok(false),
            Err(MemoryReserveFailure::Allocation(requested)) => Err(requested),
            Err(MemoryReserveFailure::Capacity) => Err(u64::MAX),
        }
    }

    /// Install an admitted journal range in the exact seen index.
    #[implements("FR-126-AC-34")]
    pub fn insert_range(
        &mut self,
        journal: &Journal,
        offset: u64,
        len: u64,
        index: usize,
        scratch: &mut Option<Scratch>,
    ) -> Result<(), SpillStorageError> {
        journal.range(offset, len)?;
        self.store(
            Identity::<[u8]>::Range {
                journal,
                offset,
                len,
            },
            None,
            index,
            scratch,
        )
    }

    fn store<Q: ExactKeyView + ?Sized>(
        &mut self,
        identity: Identity<'_, Q>,
        fingerprint: Option<u64>,
        index: usize,
        scratch: &mut Option<Scratch>,
    ) -> Result<(), SpillStorageError> {
        if let Some(error) = &self.poisoned {
            return Err(error.clone());
        }
        let entries = self
            .entries
            .checked_add(1)
            .ok_or_else(|| invalid_segment("seen-set", "verify"))?;
        if self.key_segment.is_none() {
            self.spill(scratch)?;
        }
        self.ensure_index_capacity(scratch)?;
        if self.large_range_windows {
            self.insert_disk::<SEEN_KEY_LARGE_IO_BYTES, Q>(identity, fingerprint, index)?;
        } else {
            self.insert_disk::<SEEN_KEY_SMALL_IO_BYTES, Q>(identity, fingerprint, index)?;
        }
        self.entries = entries;
        Ok(())
    }

    #[implements("FR-126-AC-34")]
    fn spill(&mut self, scratch: &mut Option<Scratch>) -> Result<(), SpillStorageError> {
        // Check before creating any file, so a refusal leaves no segment.
        if self.memory.index.capacity() != 0
            || self.memory.ranges.capacity() != 0
            || self.memory.keys.capacity() != 0
        {
            return Err(invalid_segment("seen-set", "verify"));
        }
        let scratch = match scratch {
            Some(scratch) => scratch,
            empty => empty.insert(Scratch::create("seen-set")?),
        };
        let mut keys = scratch.create_segment("seen-set", 0)?;
        let handles = scratch.create_segment("seen-set", 1)?;
        let slots = INITIAL_SEEN_SLOTS;
        let index_segment = 2;
        let mut index = scratch.create_segment("seen-set", index_segment)?;
        prepare_seen_index(&mut index, slots, index_segment)?;
        verify_seen_files(&mut keys, &mut index, slots, index_segment)?;
        self.slots = slots;
        self.next_index_segment = 3;
        let shared = Arc::new(
            keys.try_clone()
                .map_err(|error| failure("seen-set", "create", error, Some(0)))?,
        );
        self.key_segment = Some(shared);
        self.key_segment_writer = Some(keys);
        self.handle_segment = Some(handles);
        self.index_segment = Some(index);
        Ok(())
    }

    fn ensure_index_capacity(
        &mut self,
        scratch: &mut Option<Scratch>,
    ) -> Result<(), SpillStorageError> {
        if self.entries.saturating_add(1).saturating_mul(10) <= self.slots.saturating_mul(7) {
            return Ok(());
        }
        let new_slots = self
            .slots
            .checked_mul(2)
            .ok_or_else(|| invalid_segment("seen-set", "verify"))?;
        // Publish the new segment number only once the replacement is
        // installed; a failure leaves the old index and its number intact.
        let segment = self.next_index_segment;
        let next_segment = segment
            .checked_add(1)
            .ok_or_else(|| invalid_segment("seen-set", "verify"))?;
        let mut next = scratch
            .as_ref()
            .expect("a seen set segment has scratch storage")
            .create_segment("seen-set", segment)?;
        prepare_seen_index(&mut next, new_slots, segment)?;
        let old = self.index_segment.as_mut().expect("index segment exists");
        let old_segment = segment - 1;
        for slot in 0..self.slots {
            let record = read_seen_slot(old, slot, old_segment)?;
            let hash = u64::from_le_bytes(record[..8].try_into().expect("8 bytes"));
            if hash != 0 {
                let offset = u64::from_le_bytes(record[8..16].try_into().expect("8 bytes"));
                let index = u64::from_le_bytes(record[16..24].try_into().expect("8 bytes"));
                let len_and_domain =
                    u64::from_le_bytes(record[24..32].try_into().expect("8 bytes"));
                place_seen_index(
                    &mut next,
                    new_slots,
                    segment,
                    hash,
                    offset,
                    index,
                    len_and_domain,
                    #[cfg(test)]
                    &self.diagnostics,
                )?;
            }
        }
        verify_seen_index(&mut next, new_slots, segment)?;
        // Install the complete replacement first: closing the old file may
        // fail, and the set must still hold a usable index afterwards.
        let mut replaced = self.index_segment.replace(next);
        self.slots = new_slots;
        self.next_index_segment = next_segment;
        Scratch::close_segment_at("seen-set", old_segment, &mut replaced)
    }

    fn insert_disk<const WINDOW: usize, Q: ExactKeyView + ?Sized>(
        &mut self,
        identity: Identity<'_, Q>,
        fingerprint: Option<u64>,
        index_value: usize,
    ) -> Result<(), SpillStorageError> {
        let len = identity.len();
        if len >= SPILL_TYPED_KEY {
            return Err(invalid_segment("seen-set", "write"));
        }
        let (hash, len_and_domain) = match fingerprint {
            Some(fingerprint) => (fingerprint, len | SPILL_TYPED_KEY),
            None => (
                self.fingerprint_override()
                    .unwrap_or(identity.hash::<WINDOW>(
                        #[cfg(test)]
                        &self.diagnostics,
                    )?),
                len,
            ),
        };
        let keys = self
            .key_segment_writer
            .as_mut()
            .expect("key segment writer exists");
        let handles = self.handle_segment.as_mut().expect("handle segment exists");
        let index = self.index_segment.as_mut().expect("index segment exists");
        let segment = self.next_index_segment - 1;
        let (slot, prior) = find_seen_slot(
            index,
            self.slots,
            segment,
            hash,
            #[cfg(test)]
            &self.diagnostics,
        )?;
        let key_start = keys
            .metadata()
            .map_err(|error| failure("seen-set", "verify", error, Some(0)))?
            .len();
        let handle_start = handles
            .metadata()
            .map_err(|error| failure("seen-set", "verify", error, Some(1)))?
            .len();
        let write = (|| {
            let offset = append_seen_key::<WINDOW, Q>(
                keys,
                &identity,
                index_value,
                #[cfg(test)]
                &self.diagnostics,
            )?;
            inject("seen-set", "write", Some(1))?;
            handles
                .seek(SeekFrom::End(0))
                .and_then(|_| handles.write_all(&offset.to_le_bytes()))
                .map_err(|error| failure("seen-set", "write", error, Some(1)))?;
            write_seen_slot(
                index,
                slot,
                segment,
                seen_index_record(
                    hash,
                    offset,
                    u64::try_from(index_value).map_err(|_| invalid_segment("seen-set", "write"))?,
                    len_and_domain,
                ),
            )?;
            inject("seen-set", "flush", Some(0))?;
            keys.flush()
                .map_err(|error| failure("seen-set", "flush", error, Some(0)))?;
            inject("seen-set", "flush", Some(1))?;
            handles
                .flush()
                .map_err(|error| failure("seen-set", "flush", error, Some(1)))?;
            inject("seen-set", "flush", Some(segment))?;
            index
                .flush()
                .map_err(|error| failure("seen-set", "flush", error, Some(segment)))?;
            verify_seen_files(keys, index, self.slots, segment)
        })();
        if let Err(error) = write {
            let rollback = rollback_seen_insert(
                keys,
                handles,
                index,
                key_start,
                handle_start,
                slot,
                prior,
                segment,
            );
            if let Err(rollback_error) = rollback {
                self.poisoned = Some(rollback_error);
            }
            return Err(error);
        }
        Ok(())
    }

    /// Flush and close the seen-set segment.
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    pub fn close(&mut self) -> Result<(), SpillStorageError> {
        let index = Scratch::close_segment_at(
            "seen-set",
            self.next_index_segment - 1,
            &mut self.index_segment,
        );
        let handles = Scratch::close_segment_at("seen-set", 1, &mut self.handle_segment);
        let keys = match self.key_segment_writer.take() {
            Some(file) => inject("seen-set", "close", Some(0)).and_then(|()| {
                file.sync_all()
                    .map_err(|error| failure("seen-set", "close", error, Some(0)))
            }),
            None => Ok(()),
        };
        self.key_segment = None;
        index.and(handles).and(keys)
    }
}

impl Default for SeenSet {
    fn default() -> Self {
        Self::new()
    }
}

fn memory_reserve_error(error: MemoryReserveFailure) -> SpillStorageError {
    let category = match error {
        MemoryReserveFailure::Limit => "resident_limit",
        MemoryReserveFailure::Allocation(_) => "allocation",
        MemoryReserveFailure::Capacity => "capacity",
    };
    SpillStorageError {
        store: "seen-set",
        operation: "reserve",
        category,
        segment: None,
        requested_bytes: match error {
            MemoryReserveFailure::Allocation(bytes) => Some(bytes),
            _ => None,
        },
    }
}

impl Frontier {
    /// Start empty. A bounded search puts the first admitted handle on disk.
    pub fn new(memory_ceiling_bytes: Option<u64>) -> Self {
        Self {
            memory: VecDeque::new(),
            segment: None,
            read_offset: 0,
            pending: 0,
            written: 0,
            memory_ceiling_bytes,
        }
    }

    /// Reserve an in-memory FIFO slot before admitting its product state.
    /// Capacity growth is charged to the shared resident owner; disk-backed
    /// frontiers need no in-memory capacity.
    pub fn reserve_memory_push(&mut self, resident: &Resident) -> Result<bool, u64> {
        if self.memory_ceiling_bytes.is_some()
            || self.segment.is_some()
            || self.memory.len() < self.memory.capacity()
        {
            return Ok(true);
        }
        let required_capacity = self.memory.len().checked_add(1).ok_or(u64::MAX)?;
        let target_capacity = self
            .memory
            .capacity()
            .saturating_mul(2)
            .max(required_capacity);
        let target_bytes = target_capacity
            .checked_mul(size_of::<usize>())
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or(u64::MAX)?;
        if !resident.reserve_capacity(target_bytes) {
            return Ok(false);
        }
        let mut replacement = VecDeque::new();
        if replacement.try_reserve_exact(target_capacity).is_err() {
            resident.release_capacity(target_bytes);
            return Err(target_bytes);
        }
        replacement.extend(self.memory.iter().copied());
        let Some(actual_bytes) = replacement
            .capacity()
            .checked_mul(size_of::<usize>())
            .and_then(|bytes| u64::try_from(bytes).ok())
        else {
            resident.release_capacity(target_bytes);
            return Err(u64::MAX);
        };
        if actual_bytes > target_bytes && !resident.reserve_capacity(actual_bytes - target_bytes) {
            resident.release_capacity(target_bytes);
            return Ok(false);
        }
        if actual_bytes < target_bytes {
            resident.release_capacity(target_bytes - actual_bytes);
        }
        let old_bytes = u64::try_from(self.memory.capacity().saturating_mul(size_of::<usize>()))
            .unwrap_or(u64::MAX);
        self.memory = replacement;
        resident.release_capacity(old_bytes);
        Ok(true)
    }

    /// Append a handle, preserving insertion order across a spill.
    #[implements("FR-126-AC-34")]
    pub fn push_back(
        &mut self,
        handle: usize,
        scratch: &mut Option<Scratch>,
    ) -> Result<(), SpillStorageError> {
        let prepared = self.prepare_push_back(handle, scratch)?;
        self.commit_push_back(prepared);
        Ok(())
    }

    /// Stage an append without making it visible to `pop_front`.
    ///
    /// For a disk-backed queue, the bytes are written and verified at the
    /// current unpublished tail. Dropping the token leaves `pending` and
    /// `written` unchanged, so a later preparation can replace that tail.
    pub fn prepare_push_back(
        &mut self,
        handle: usize,
        scratch: &mut Option<Scratch>,
    ) -> Result<PreparedFrontierPush, SpillStorageError> {
        let handle = u64::try_from(handle).map_err(|_| SpillStorageError {
            store: "frontier",
            operation: "verify",
            category: "handle_out_of_range",
            segment: Some(0),
            requested_bytes: None,
        })?;
        if self.segment.is_none() && self.memory_ceiling_bytes.is_some() {
            self.spill(scratch)?;
        }
        let pending = self
            .pending
            .checked_add(1)
            .ok_or_else(|| invalid_segment("frontier", "verify"))?;
        if let Some(segment) = &mut self.segment {
            let written = self
                .written
                .checked_add(1)
                .ok_or_else(|| invalid_segment("frontier", "verify"))?;
            let expected = written
                .checked_mul(8)
                .ok_or_else(|| invalid_segment("frontier", "verify"))?;
            inject("frontier", "write", Some(0))?;
            segment
                .set_len(expected.saturating_sub(8))
                .and_then(|_| segment.seek(SeekFrom::Start(expected.saturating_sub(8))))
                .and_then(|_| segment.write_all(&handle.to_le_bytes()))
                .map_err(|error| failure("frontier", "write", error, Some(0)))?;
            inject("frontier", "flush", Some(0))?;
            segment
                .flush()
                .map_err(|error| failure("frontier", "flush", error, Some(0)))?;
            inject("frontier", "verify", Some(0))?;
            if segment
                .metadata()
                .map_err(|error| failure("frontier", "verify", error, Some(0)))?
                .len()
                != expected
            {
                return Err(invalid_segment("frontier", "verify"));
            }
            Ok(PreparedFrontierPush {
                handle: usize::try_from(handle).map_err(|_| SpillStorageError {
                    store: "frontier",
                    operation: "verify",
                    category: "handle_out_of_range",
                    segment: Some(0),
                    requested_bytes: None,
                })?,
                written: Some(written),
                pending,
            })
        } else {
            let handle = usize::try_from(handle).map_err(|_| SpillStorageError {
                store: "frontier",
                operation: "verify",
                category: "handle_out_of_range",
                segment: Some(0),
                requested_bytes: None,
            })?;
            self.memory.try_reserve(1).map_err(|_| {
                memory_reserve_error(MemoryReserveFailure::Allocation(size_of::<usize>() as u64))
            })?;
            Ok(PreparedFrontierPush {
                handle,
                written: None,
                pending,
            })
        }
    }

    /// Make a prepared append visible. The token can only be created by this
    /// queue after its bytes and capacity have been staged.
    pub fn commit_push_back(&mut self, prepared: PreparedFrontierPush) {
        if let Some(written) = prepared.written {
            self.written = written;
        } else {
            self.memory.push_back(prepared.handle);
        }
        self.pending = prepared.pending;
    }

    /// Take the oldest handle, restoring the exact breadth-first order.
    #[implements("FR-126-AC-34")]
    pub fn pop_front(&mut self) -> Result<Option<usize>, SpillStorageError> {
        if self.pending == 0 {
            return Ok(None);
        }
        let value = if let Some(segment) = &mut self.segment {
            inject("frontier", "read", Some(0))?;
            let mut bytes = [0; 8];
            segment
                .seek(SeekFrom::Start(self.read_offset))
                .and_then(|_| segment.read_exact(&mut bytes))
                .map_err(|error| failure("frontier", "read", error, Some(0)))?;
            self.read_offset = self
                .read_offset
                .checked_add(8)
                .ok_or_else(|| invalid_segment("frontier", "verify"))?;
            usize::try_from(u64::from_le_bytes(bytes)).map_err(|_| SpillStorageError {
                store: "frontier",
                operation: "verify",
                category: "handle_out_of_range",
                segment: Some(0),
                requested_bytes: None,
            })?
        } else {
            self.memory
                .pop_front()
                .expect("pending memory handle exists")
        };
        self.pending -= 1;
        Ok(Some(value))
    }

    /// Read one handle relative to the current FIFO head without retaining a batch.
    #[implements("FR-126-AC-34")]
    pub fn peek_at(&self, ordinal: usize) -> Result<Option<usize>, SpillStorageError> {
        if ordinal as u64 >= self.pending {
            return Ok(None);
        }
        let Some(segment) = &self.segment else {
            return Ok(self.memory.get(ordinal).copied());
        };
        let at = (ordinal as u64)
            .checked_mul(8)
            .and_then(|skip| self.read_offset.checked_add(skip))
            .ok_or_else(|| invalid_segment("frontier", "verify"))?;
        inject("frontier", "read", Some(0))?;
        let mut bytes = [0; 8];
        segment
            .read_exact_at(&mut bytes, at)
            .map_err(|error| failure("frontier", "read", error, Some(0)))?;
        usize::try_from(u64::from_le_bytes(bytes))
            .map(Some)
            .map_err(|_| invalid_segment("frontier", "verify"))
    }

    /// Read an already funded batch of worker handles without consuming it.
    #[implements("FR-126-AC-34")]
    pub fn peek_front(&mut self, limit: usize) -> Result<Vec<usize>, SpillStorageError> {
        let count = usize::try_from(self.pending)
            .unwrap_or(usize::MAX)
            .min(limit);
        if self.memory_ceiling_bytes.is_some() {
            Err(invalid_segment("frontier", "verify"))
        } else {
            Ok(self.memory.iter().take(count).copied().collect())
        }
    }

    /// Whether no unconsumed node handles remain.
    #[implements("FR-126-AC-34")]
    pub fn is_empty(&self) -> bool {
        self.pending == 0
    }

    /// A bounded queue creates the segment on its first admitted handle.
    #[implements("FR-126-AC-34")]
    fn spill(&mut self, scratch: &mut Option<Scratch>) -> Result<(), SpillStorageError> {
        let scratch = match scratch {
            Some(scratch) => scratch,
            empty => empty.insert(Scratch::create("frontier")?),
        };
        self.segment = Some(scratch.create_segment("frontier", 0)?);
        Ok(())
    }

    /// Flush and close the frontier segment.
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    pub fn close(&mut self) -> Result<(), SpillStorageError> {
        Scratch::close_segment_at("frontier", 0, &mut self.segment)
    }
}

impl Scratch {
    /// Create private scratch lazily, only after a run needs to spill.
    #[implements("FR-126-AC-34", "FR-126-AC-35", "NFR-139-AC-1")]
    pub fn create(store: &'static str) -> Result<Self, SpillStorageError> {
        inject(store, "create", None)?;
        let base = std::env::temp_dir();
        for _ in 0..32 {
            let nonce = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_or(0, |duration| duration.as_nanos());
            let id = NEXT_SCRATCH_ID.fetch_add(1, Ordering::Relaxed);
            let mut path = PathBuf::with_capacity(base.as_os_str().len() + DIRECTORY_BYTES);
            path.push(&base);
            path.push("fsl-model-check-");
            let mut suffix = [0; 49];
            let mut cursor = io::Cursor::new(suffix.as_mut_slice());
            write!(&mut cursor, "{nonce:x}-{id:x}")
                .map_err(|error| failure(store, "create", error, None))?;
            let len = cursor.position() as usize;
            path.as_mut_os_string()
                .push(std::str::from_utf8(&suffix[..len]).expect("hex digits and dash"));
            match fs::create_dir(&path) {
                Ok(()) => {
                    #[cfg(unix)]
                    if let Err(error) =
                        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))
                    {
                        let _ = fs::remove_dir_all(&path);
                        return Err(failure(store, "create", error, None));
                    }
                    return Ok(Self {
                        path,
                        store,
                        removed: false,
                    });
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(failure(store, "create", error, None)),
            }
        }
        Err(SpillStorageError {
            store,
            operation: "create",
            category: "other",
            segment: None,
            requested_bytes: None,
        })
    }

    /// Create one new segment file in this run's scratch directory.
    pub(crate) fn create_segment(
        &self,
        store: &'static str,
        segment: u64,
    ) -> Result<File, SpillStorageError> {
        inject(store, "create", Some(segment))?;
        let mut path = PathBuf::with_capacity(self.path.as_os_str().len() + SEGMENT_BYTES);
        path.push(&self.path);
        let mut name = [0; SEGMENT_BYTES - 1];
        let mut cursor = io::Cursor::new(name.as_mut_slice());
        write!(&mut cursor, "{store}-{segment:016x}.bin")
            .map_err(|error| failure(store, "create", error, Some(segment)))?;
        let len = cursor.position() as usize;
        path.push(std::str::from_utf8(&name[..len]).expect("store name and hexadecimal segment"));
        #[cfg(feature = "test-support")]
        roots::observe(
            std::mem::size_of_val(&path)
                + path.capacity()
                + std::mem::size_of_val(&name)
                + size_of::<io::Cursor<&mut [u8]>>()
                + size_of::<File>(),
        );
        OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(path)
            .map_err(|error| failure(store, "create", error, Some(segment)))
    }

    /// Create the exact-key spool inside the run's private scratch directory.
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    pub fn create_state_key_store(&self) -> Result<StateKeyStore, SpillStorageError> {
        Ok(StateKeyStore {
            file: Arc::new(self.create_segment("seen-set", STATE_KEY_SEGMENT)?),
        })
    }

    /// Remove this run's scratch before returning its model-check result.
    #[implements("FR-126-AC-34")]
    pub fn remove(&mut self) -> Result<(), SpillStorageError> {
        if self.removed {
            return Ok(());
        }
        inject(self.store, "remove", None)?;
        fs::remove_dir_all(&self.path)
            .map_err(|error| failure(self.store, "remove", error, None))?;
        self.removed = true;
        #[cfg(feature = "test-support")]
        SCRATCH_REMOVAL_OBSERVER.with(|observer| {
            if let Some(observer) = observer.get() {
                observer(self.store, &self.path);
            }
        });
        Ok(())
    }

    /// Flush and close a segment before deleting the run directory.
    fn close_segment_at(
        store: &'static str,
        ordinal: u64,
        segment: &mut Option<File>,
    ) -> Result<(), SpillStorageError> {
        let Some(file) = segment.take() else {
            return Ok(());
        };
        inject(store, "close", Some(ordinal))?;
        file.sync_all()
            .map_err(|error| failure(store, "close", error, Some(ordinal)))?;
        Ok(())
    }
}

impl StateKeyStore {
    /// Append one canonical state key and return its stable byte range.
    #[implements("FR-126-AC-34")]
    pub fn append(&mut self, key: &[u8]) -> Result<(u64, u64), SpillStorageError> {
        inject("seen-set", "write", Some(STATE_KEY_SEGMENT))?;
        let offset = self
            .file
            .metadata()
            .map_err(|error| failure("seen-set", "verify", error, Some(STATE_KEY_SEGMENT)))?
            .len();
        let len = u64::try_from(key.len()).map_err(|_| invalid_segment("seen-set", "write"))?;
        let start = offset
            .checked_add(8)
            .filter(|start| start.checked_add(len).is_some())
            .ok_or_else(|| invalid_segment("seen-set", "write"))?;
        self.file
            .write_all_at(&len.to_le_bytes(), offset)
            .and_then(|_| self.file.write_all_at(key, start))
            .map_err(|error| failure("seen-set", "write", error, Some(STATE_KEY_SEGMENT)))?;
        Ok((start, len))
    }

    /// Keep an exact certificate key as a range in the run's state-key spool.
    pub fn reference(&self, offset: u64, len: u64) -> Result<StateKey, SpillStorageError> {
        let len = usize::try_from(len).map_err(|_| invalid_segment("seen-set", "read"))?;
        StateKey::from_file_range(Arc::clone(&self.file), offset, len)
            .map_err(|error| failure("seen-set", "read", error, Some(STATE_KEY_SEGMENT)))
    }

    /// Check a reconstructed identity without allocating a second key.
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    pub fn matches(&self, offset: u64, len: u64, bytes: &[u8]) -> Result<bool, SpillStorageError> {
        if len != bytes.len() as u64 {
            return Ok(false);
        }
        let mut block = [0; 32];
        let mut at = offset;
        for chunk in bytes.chunks(block.len()) {
            inject("seen-set", "read", Some(STATE_KEY_SEGMENT))?;
            self.file
                .read_exact_at(&mut block[..chunk.len()], at)
                .map_err(|error| failure("seen-set", "read", error, Some(STATE_KEY_SEGMENT)))?;
            if chunk != &block[..chunk.len()] {
                return Ok(false);
            }
            at = at
                .checked_add(chunk.len() as u64)
                .ok_or_else(|| invalid_segment("seen-set", "read"))?;
        }
        Ok(true)
    }

    /// Finalize the writer. Published certificate references retain a read handle.
    #[implements("FR-126-AC-35")]
    pub fn close(&self) -> Result<(), SpillStorageError> {
        let segment = Some(STATE_KEY_SEGMENT);
        inject("seen-set", "flush", segment)?;
        self.file
            .sync_all()
            .map_err(|error| failure("seen-set", "flush", error, segment))?;
        inject("seen-set", "verify", segment)?;
        self.file
            .metadata()
            .map_err(|error| failure("seen-set", "verify", error, segment))?;
        inject("seen-set", "close", segment)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if !self.removed {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

/// Borrowed exact key provided by the spill backend without erasing its type.
pub enum SeenKeyView<'a> {
    /// Key bytes held in the in-memory seen set.
    Memory(&'a [u8]),
    /// Key bytes read from a retained spill segment.
    File(FileKeyView<'a>),
}

impl ExactKeyView for SeenKeyView<'_> {
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        match self {
            Self::Memory(bytes) => bytes.visit_chunks(visitor),
            Self::File(view) => view.visit_chunks(visitor),
        }
    }

    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        match self {
            Self::Memory(bytes) => bytes.exact_len(),
            Self::File(view) => view.exact_len(),
        }
    }
}

#[derive(Clone, Copy)]
/// Read-only file slice used by a spill-backed `SeenSet` key loan.
pub struct FileKeyView<'a> {
    file: &'a File,
    offset: u64,
    len: u64,
}

impl ExactKeyView for FileKeyView<'_> {
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        let mut buffer = [0_u8; 32];
        let mut offset = 0_u64;
        while offset < self.len {
            let count = usize::try_from((self.len - offset).min(buffer.len() as u64))
                .map_err(|_| ExactKeyAccessError::Read)?;
            let copied = self.read_at(offset, &mut buffer[..count])?;
            if copied != count {
                return Err(ExactKeyAccessError::Read);
            }
            visitor(&buffer[..copied])?;
            offset = offset
                .checked_add(u64::try_from(copied).map_err(|_| ExactKeyAccessError::Read)?)
                .ok_or(ExactKeyAccessError::Read)?;
        }
        Ok(())
    }

    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        Ok(self.len)
    }

    fn read_at(&self, offset: u64, output: &mut [u8]) -> Result<usize, ExactKeyAccessError> {
        if offset >= self.len || output.is_empty() {
            return Ok(0);
        }
        let count = usize::try_from((self.len - offset).min(output.len() as u64))
            .map_err(|_| ExactKeyAccessError::Read)?;
        let absolute = self
            .offset
            .checked_add(offset)
            .ok_or(ExactKeyAccessError::Read)?;
        inject("seen-set", "read", Some(0)).map_err(|_| ExactKeyAccessError::Read)?;
        self.file
            .read_exact_at(&mut output[..count], absolute)
            .map_err(|_| ExactKeyAccessError::Read)?;
        Ok(count)
    }
}

enum Identity<'a, Q: ?Sized> {
    Bytes(&'a [u8]),
    View {
        view: &'a Q,
        len: u64,
    },
    Range {
        journal: &'a Journal,
        offset: u64,
        len: u64,
    },
}

impl<Q: ExactKeyView + ?Sized> Identity<'_, Q> {
    fn len(&self) -> u64 {
        match self {
            Self::Bytes(bytes) => bytes.len() as u64,
            Self::View { len, .. } => *len,
            Self::Range { len, .. } => *len,
        }
    }

    fn chunks<const WINDOW: usize>(
        &self,
        mut visit: impl FnMut(&[u8]) -> Result<bool, SpillStorageError>,
        #[cfg(test)] diagnostics: &Cell<SeenDiagnostics>,
    ) -> Result<bool, SpillStorageError> {
        match self {
            Self::Bytes(bytes) => {
                for chunk in bytes.chunks(32) {
                    if !visit(chunk)? {
                        return Ok(false);
                    }
                }
            }
            Self::View { view, .. } => {
                let mut keep_going = true;
                view.visit_chunks(&mut |chunk| {
                    if keep_going {
                        keep_going = visit(chunk).map_err(|error| match error {
                            SpillStorageError { .. } => ExactKeyAccessError::Read,
                        })?;
                    }
                    Ok(())
                })
                .map_err(|_| invalid_segment("seen-set", "read"))?;
                return Ok(keep_going);
            }
            Self::Range {
                journal,
                offset,
                len,
            } => {
                let mut offset = *offset;
                let mut len = *len;
                let mut window = [0; WINDOW];
                while len != 0 {
                    let count = len.min(WINDOW as u64);
                    let chunk = &mut window[..count as usize];
                    journal.read_at(offset, chunk)?;
                    #[cfg(test)]
                    diagnostics.update(|mut counts| {
                        counts.journal_chunk_reads = counts.journal_chunk_reads.saturating_add(1);
                        counts
                    });
                    if !visit(chunk)? {
                        return Ok(false);
                    }
                    offset += count;
                    len -= count;
                }
            }
        }
        Ok(true)
    }

    fn hash<const WINDOW: usize>(
        &self,
        #[cfg(test)] diagnostics: &Cell<SeenDiagnostics>,
    ) -> Result<u64, SpillStorageError> {
        #[cfg(test)]
        diagnostics.update(|mut counts| {
            counts.hash_calls = counts.hash_calls.saturating_add(1);
            counts.hash_bytes = counts.hash_bytes.saturating_add(self.len());
            counts
        });
        let mut fingerprint = ExactKeyFingerprintBuilder::default();
        self.chunks::<WINDOW>(
            |chunk| {
                fingerprint
                    .update(chunk)
                    .ok_or_else(|| invalid_segment("seen-set", "verify"))?;
                Ok(true)
            },
            #[cfg(test)]
            diagnostics,
        )?;
        Ok(fingerprint.finish())
    }
}

fn slot_offset(slot: u64) -> Result<u64, SpillStorageError> {
    slot.checked_mul(SEEN_SLOT_BYTES)
        .ok_or_else(|| invalid_segment("seen-set", "verify"))
}

fn prepare_seen_index(index: &mut File, slots: u64, segment: u64) -> Result<(), SpillStorageError> {
    inject("seen-set", "write", Some(segment))?;
    index
        .set_len(slot_offset(slots)?)
        .and_then(|_| index.seek(SeekFrom::Start(0)).map(|_| ()))
        .map_err(|error| failure("seen-set", "write", error, Some(segment)))?;
    inject("seen-set", "flush", Some(segment))?;
    index
        .flush()
        .map_err(|error| failure("seen-set", "flush", error, Some(segment)))?;
    verify_seen_index(index, slots, segment)
}

fn append_seen_key<const WINDOW: usize, Q: ExactKeyView + ?Sized>(
    keys: &mut File,
    identity: &Identity<'_, Q>,
    value: usize,
    #[cfg(test)] diagnostics: &Cell<SeenDiagnostics>,
) -> Result<u64, SpillStorageError> {
    let segment = 0;
    let offset = keys
        .metadata()
        .map_err(|error| failure("seen-set", "verify", error, Some(segment)))?
        .len();
    let len = identity.len();
    offset
        .checked_add(16)
        .and_then(|n| n.checked_add(len))
        .ok_or_else(|| invalid_segment("seen-set", "write"))?;
    let value = u64::try_from(value).map_err(|_| invalid_segment("seen-set", "write"))?;
    inject("seen-set", "write", Some(segment))?;
    keys.seek(SeekFrom::End(0))
        .and_then(|_| keys.write_all(&len.to_le_bytes()))
        .and_then(|_| keys.write_all(&value.to_le_bytes()))
        .map_err(|error| failure("seen-set", "write", error, Some(segment)))?;
    identity.chunks::<WINDOW>(
        |chunk| {
            keys.write_all(chunk)
                .map_err(|error| failure("seen-set", "write", error, Some(segment)))?;
            Ok(true)
        },
        #[cfg(test)]
        diagnostics,
    )?;
    Ok(offset)
}

fn seen_key_matches<const WINDOW: usize, Q: ExactKeyView + ?Sized>(
    keys: &File,
    offset: u64,
    expected_len: u64,
    identity: &Identity<'_, Q>,
    #[cfg(test)] diagnostics: &Cell<SeenDiagnostics>,
) -> Result<bool, SpillStorageError> {
    let segment = 0;
    inject("seen-set", "read", Some(segment))?;
    let mut header = [0; 16];
    keys.read_exact_at(&mut header, offset)
        .map_err(|error| failure("seen-set", "read", error, Some(segment)))?;
    let stored_len = u64::from_le_bytes(header[..8].try_into().expect("8 bytes"));
    if stored_len != expected_len {
        return Err(invalid_segment("seen-set", "verify"));
    }
    if stored_len != identity.len() {
        return Ok(false);
    }
    let mut buffer = [0; WINDOW];
    #[cfg(feature = "test-support")]
    roots::observe(std::mem::size_of_val(&buffer) + WINDOW);
    let mut data_offset = offset
        .checked_add(16)
        .ok_or_else(|| invalid_segment("seen-set", "read"))?;
    identity.chunks::<WINDOW>(
        |chunk| {
            for bytes in chunk.chunks(buffer.len()) {
                inject("seen-set", "read", Some(segment))?;
                keys.read_exact_at(&mut buffer[..bytes.len()], data_offset)
                    .map_err(|error| failure("seen-set", "read", error, Some(segment)))?;
                data_offset = data_offset
                    .checked_add(
                        u64::try_from(bytes.len())
                            .map_err(|_| invalid_segment("seen-set", "read"))?,
                    )
                    .ok_or_else(|| invalid_segment("seen-set", "read"))?;
                if &buffer[..bytes.len()] != bytes {
                    return Ok(false);
                }
            }
            Ok(true)
        },
        #[cfg(test)]
        diagnostics,
    )
}

fn read_seen_slot(index: &File, slot: u64, segment: u64) -> Result<[u8; 32], SpillStorageError> {
    inject("seen-set", "read", Some(segment))?;
    let mut bytes = [0; 32];
    index
        .read_exact_at(&mut bytes, slot_offset(slot)?)
        .map_err(|error| failure("seen-set", "read", error, Some(segment)))?;
    Ok(bytes)
}

fn seen_index_record(hash: u64, offset: u64, value: u64, len_and_domain: u64) -> [u8; 32] {
    let mut record = [0; 32];
    record[..8].copy_from_slice(&hash.to_le_bytes());
    record[8..16].copy_from_slice(&offset.to_le_bytes());
    record[16..24].copy_from_slice(&value.to_le_bytes());
    record[24..32].copy_from_slice(&len_and_domain.to_le_bytes());
    record
}

fn find_seen_slot(
    index: &File,
    slots: u64,
    segment: u64,
    hash: u64,
    #[cfg(test)] diagnostics: &Cell<SeenDiagnostics>,
) -> Result<(u64, [u8; 32]), SpillStorageError> {
    if slots == 0 || hash == 0 {
        return Err(invalid_segment("seen-set", "verify"));
    }
    let mut slot = hash % slots;
    for _ in 0..slots {
        #[cfg(test)]
        diagnostics.update(|mut counts| {
            counts.insert_index_probes = counts.insert_index_probes.saturating_add(1);
            counts
        });
        let existing = read_seen_slot(index, slot, segment)?;
        let existing_hash = u64::from_le_bytes(existing[..8].try_into().expect("8 bytes"));
        if existing_hash == 0 {
            return Ok((slot, existing));
        }
        slot = (slot + 1) % slots;
    }
    Err(invalid_segment("seen-set", "verify"))
}

fn write_seen_slot(
    index: &mut File,
    slot: u64,
    segment: u64,
    record: [u8; 32],
) -> Result<(), SpillStorageError> {
    inject("seen-set", "write", Some(segment))?;
    index
        .seek(SeekFrom::Start(slot_offset(slot)?))
        .and_then(|_| index.write_all(&record))
        .map_err(|error| failure("seen-set", "write", error, Some(segment)))
}

fn rollback_seen_insert(
    keys: &mut File,
    handles: &mut File,
    index: &mut File,
    key_start: u64,
    handle_start: u64,
    slot: u64,
    prior: [u8; 32],
    segment: u64,
) -> Result<(), SpillStorageError> {
    let mut first_error = None;
    let index_rollback = index
        .seek(SeekFrom::Start(slot_offset(slot)?))
        .and_then(|_| index.write_all(&prior))
        .and_then(|_| index.flush())
        .map_err(|error| failure("seen-set", "write", error, Some(segment)));
    if let Err(error) = index_rollback {
        first_error = Some(error);
    }
    for (file, length, number) in [(handles, handle_start, 1), (keys, key_start, 0)] {
        let rollback = file
            .set_len(length)
            .and_then(|_| file.flush())
            .map_err(|error| failure("seen-set", "write", error, Some(number)));
        if first_error.is_none() {
            first_error = rollback.err();
        }
    }
    first_error.map_or(Ok(()), Err)
}

fn place_seen_index(
    index: &mut File,
    slots: u64,
    segment: u64,
    hash: u64,
    offset: u64,
    value: u64,
    len_and_domain: u64,
    #[cfg(test)] diagnostics: &Cell<SeenDiagnostics>,
) -> Result<(), SpillStorageError> {
    let (slot, existing) = find_seen_slot(
        index,
        slots,
        segment,
        hash,
        #[cfg(test)]
        diagnostics,
    )?;
    #[cfg(feature = "test-support")]
    roots::observe(std::mem::size_of::<[u8; 32]>() * 2);
    write_seen_slot(
        index,
        slot,
        segment,
        seen_index_record(hash, offset, value, len_and_domain),
    )?;
    let _ = existing;
    Ok(())
}

fn verify_seen_index(index: &mut File, slots: u64, segment: u64) -> Result<(), SpillStorageError> {
    inject("seen-set", "verify", Some(segment))?;
    if index
        .metadata()
        .map_err(|error| failure("seen-set", "verify", error, Some(segment)))?
        .len()
        != slot_offset(slots)?
    {
        return Err(invalid_segment("seen-set", "verify"));
    }
    Ok(())
}

fn verify_seen_files(
    keys: &mut File,
    index: &mut File,
    slots: u64,
    index_segment: u64,
) -> Result<(), SpillStorageError> {
    let len = keys
        .metadata()
        .map_err(|error| failure("seen-set", "verify", error, Some(0)))?
        .len();
    if len != 0 && len < 16 {
        return Err(invalid_segment("seen-set", "verify"));
    }
    verify_seen_index(index, slots, index_segment)
}

#[implements("FR-126-AC-35")]
fn failure(
    store: &'static str,
    operation: &'static str,
    error: io::Error,
    segment: Option<u64>,
) -> SpillStorageError {
    SpillStorageError {
        store,
        operation,
        category: match error.kind() {
            io::ErrorKind::PermissionDenied => "permission-denied",
            io::ErrorKind::InvalidData | io::ErrorKind::UnexpectedEof => "invalid-data",
            io::ErrorKind::StorageFull => "no-space",
            _ => "other",
        },
        segment,
        requested_bytes: None,
    }
}

fn invalid_segment(store: &'static str, operation: &'static str) -> SpillStorageError {
    SpillStorageError {
        store,
        operation,
        category: "invalid-data",
        segment: Some(0),
        requested_bytes: None,
    }
}

#[cfg(feature = "test-support")]
/// Inject one matching storage failure into the next EN-1 model-check run.
pub fn inject_failure_once(store: &'static str, operation: &'static str) {
    NEXT_FAILURE.with(|next| *next.borrow_mut() = Some((store, operation)));
}

/// Observe scratch-directory removal on the current test thread.
#[cfg(feature = "test-support")]
pub fn observe_scratch_removals_for_test(observer: Option<fn(&'static str, &Path)>) {
    SCRATCH_REMOVAL_OBSERVER.with(|slot| slot.set(observer));
}

fn inject(
    store: &'static str,
    operation: &'static str,
    segment: Option<u64>,
) -> Result<(), SpillStorageError> {
    #[cfg(feature = "test-support")]
    if NEXT_FAILURE.with(|next| {
        let mut next = next.borrow_mut();
        if *next == Some((store, operation)) {
            next.take().is_some()
        } else {
            false
        }
    }) {
        return Err(SpillStorageError {
            store,
            operation,
            category: "other",
            segment,
            requested_bytes: None,
        });
    }
    let _ = (store, operation, segment);
    Ok(())
}

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

#[cfg(test)]
mod typed_backend_tests {
    use super::SeenSetBackend;
    use fsl_eval_kernel::exact_key_index::{
        ExactKeyBackend, ExactKeyFingerprint, TypedExactKeyBackend,
    };

    #[test]
    fn spill_typed_index_grows_and_resolves_full_equality_collisions() {
        let mut backend = SeenSetBackend::<()>::new(Some(1));
        let retained: Vec<u64> = (0..96).collect();
        for handle in 0..retained.len() {
            TypedExactKeyBackend::reserve_typed_insert(&mut backend, 37).unwrap();
            TypedExactKeyBackend::insert_by_fingerprint(&mut backend, 37, handle).unwrap();
        }
        assert_eq!(
            TypedExactKeyBackend::lookup_by_fingerprint(&backend, 37, &mut |handle| retained
                [handle]
                == 74)
            .unwrap(),
            Some(74)
        );
        assert_eq!(
            TypedExactKeyBackend::lookup_by_fingerprint(&backend, 37, &mut |handle| retained
                [handle]
                == 900)
            .unwrap(),
            None
        );
        backend.close().unwrap();
    }

    #[test]
    fn spill_backend_keeps_byte_and_typed_domains_separate() {
        let mut backend = SeenSetBackend::<Vec<u8>>::new(None);
        ExactKeyBackend::<Vec<u8>>::insert(&mut backend, Vec::new(), 0).unwrap();
        TypedExactKeyBackend::reserve_typed_insert(&mut backend, b"".exact_key_fingerprint())
            .unwrap();
        TypedExactKeyBackend::insert_by_fingerprint(&mut backend, b"".exact_key_fingerprint(), 1)
            .unwrap();
        assert_eq!(
            ExactKeyBackend::<Vec<u8>>::lookup(&backend, b"" as &[u8]).unwrap(),
            Some(0)
        );
        assert_eq!(
            TypedExactKeyBackend::lookup_by_fingerprint(
                &backend,
                b"".exact_key_fingerprint(),
                &mut |handle| handle == 0
            )
            .unwrap(),
            None
        );
        assert_eq!(
            TypedExactKeyBackend::lookup_by_fingerprint(
                &backend,
                b"".exact_key_fingerprint(),
                &mut |handle| handle == 1
            )
            .unwrap(),
            Some(1)
        );
        backend.close().unwrap();
    }
}
