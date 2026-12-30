// SPDX-License-Identifier: AGPL-3.0-or-later
//! Owner-scoped exact model rows and product keys.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::{Mutex, MutexGuard};

use crate::row_view::{RowRef, RowSchema};
use filament_exact::StorageLease;
use ix_trace_rs::implements;
use triomphe::Arc;

#[derive(Debug)]
struct OwnerTag;

/// A row handle meaningful only in the arena that allocated it.
#[derive(Debug)]
pub struct ModelRowId {
    owner: Arc<OwnerTag>,
    data: Arc<Mutex<ArenaData>>,
    index: u64,
    lease_group: Option<usize>,
}

impl Clone for ModelRowId {
    fn clone(&self) -> Self {
        let mut data = self
            .data
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        if let Some(row) = data
            .rows
            .get_mut(usize::try_from(self.index).expect("row index fits usize"))
            .and_then(Option::as_mut)
        {
            row.references = row
                .references
                .checked_add(1)
                .expect("live row reference count does not overflow");
            if let Some(group_index) = self.lease_group {
                let group = row.lease_groups[group_index]
                    .as_mut()
                    .expect("live row lease group stays present");
                group.references = group
                    .references
                    .checked_add(1)
                    .expect("live row lease reference count does not overflow");
            }
        }
        Self {
            owner: Arc::clone(&self.owner),
            data: Arc::clone(&self.data),
            index: self.index,
            lease_group: self.lease_group,
        }
    }
}

impl Drop for ModelRowId {
    fn drop(&mut self) {
        let Ok(index) = usize::try_from(self.index) else {
            return;
        };
        let mut data = self
            .data
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        let Some(row) = data.rows.get_mut(index).and_then(Option::as_mut) else {
            return;
        };
        row.references -= 1;
        let mut released_lease = None;
        if let Some(group_index) = self.lease_group {
            let Some(group) = row.lease_groups[group_index].as_mut() else {
                return;
            };
            group.references -= 1;
            if group.references == 0 {
                released_lease = row.lease_groups[group_index]
                    .take()
                    .map(|group| group.lease);
            }
        }
        if row.references != 0 {
            return;
        }
        let Some(row) = data.rows[index].as_mut() else {
            return;
        };
        let hash = row.hash;
        if let Some(mut lease) = released_lease {
            if row.metadata_lease.is_none() {
                let row_bytes = row.bytes.as_ref().map_or(0, |bytes| bytes.capacity());
                let metadata_bytes =
                    ModelRowArena::one_row_storage_bytes(row_bytes).saturating_sub(row_bytes);
                let _ = lease.resize(u64::try_from(metadata_bytes).unwrap_or(u64::MAX));
                row.metadata_lease = Some(lease);
            }
        }
        row.bytes = None;
        row.lease_groups = Vec::new();
        row.references = 0;
        if let Some(bucket) = data.buckets.get_mut(&hash) {
            bucket.retain(|candidate| *candidate != self.index);
            if bucket.is_empty() {
                data.buckets.remove(&hash);
            }
        }
        data.free_indices.push(self.index);
        if data.buckets.is_empty() {
            data.rows.clear();
            data.rows.shrink_to_fit();
            data.free_indices.clear();
            data.free_indices.shrink_to_fit();
            data.buckets.shrink_to_fit();
            data.metadata_leases.clear();
            data.metadata_leases.shrink_to_fit();
        }
    }
}

impl ModelRowId {
    /// The stable offset within its owning arena.
    #[must_use]
    pub const fn offset(&self) -> u64 {
        self.index
    }

    fn belongs_to(&self, owner: &Arc<OwnerTag>) -> bool {
        Arc::ptr_eq(&self.owner, owner)
    }
}

impl PartialEq for ModelRowId {
    fn eq(&self, other: &Self) -> bool {
        self.index == other.index && Arc::ptr_eq(&self.owner, &other.owner)
    }
}

impl Eq for ModelRowId {}

impl Hash for ModelRowId {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (Arc::as_ptr(&self.owner) as usize).hash(state);
        self.index.hash(state);
    }
}

/// Exact row storage failures.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ModelRowError {
    /// A row or index allocation could not be reserved.
    Allocation,
    /// The arena exhausted its representable row offsets.
    OffsetOverflow,
    /// The arena exhausted the reference count for a live row.
    ReferenceOverflow,
    /// The supplied lease is smaller than the row and its required index metadata.
    InsufficientLease,
    /// A product key contains a row from a different owner.
    WrongOwner,
    /// A row handle is not live in the named arena.
    UnknownRow,
    /// A row tile must contain at least one byte.
    EmptyTile,
    /// The supplied schema descriptor is invalid.
    InvalidSchema,
    /// A retained row has a byte length different from its schema.
    InvalidLength,
    /// A retained row contains non-zero canonical padding bits.
    NonCanonicalPadding,
    /// A field view belongs to another schema.
    WrongSchema,
    /// The stable borrowed-row storage contract is declared but not implemented yet.
    NotImplemented,
}

/// Arena interface bound to a single immutable schema at construction.
/// Only the publication owner interns rows. A reader cannot relabel a stored
/// ID with an arbitrary schema, even one with the same byte length.
pub trait SchemaRows {
    /// The authoritative schema of every row retained by this owner.
    fn schema(&self) -> RowSchema;

    /// Confirm structural equality on hash collisions before allocating an ID.
    /// Reject foreign schemas and invalid segment references before publication.
    #[implements("FR-1097-AC-7")]
    fn intern_row(&mut self, row: RowRef<'_>) -> Result<ModelRowId, ModelRowError>;

    /// Pin one immutable row for a synchronous read. Reject foreign and stale IDs.
    #[implements("FR-1097-AC-7")]
    fn with_row_view<R>(
        &self,
        id: &ModelRowId,
        visit: impl FnOnce(RowRef<'_>) -> R,
    ) -> Result<R, ModelRowError>;

    /// Compare full semantic contents, resolving each owner's own segments.
    #[implements("FR-1097-AC-7")]
    fn equivalent(
        &self,
        left: &ModelRowId,
        other: &Self,
        right: &ModelRowId,
    ) -> Result<bool, ModelRowError>;
}

/// A no-copy sequence of bounded byte slices over a row borrowed by an arena.
///
/// The iterator is only available inside [`ModelRowArena::with_row_tiles`],
/// which keeps the row's backing lease alive for the whole callback.
#[derive(Clone, Debug)]
pub struct RowTiles<'a> {
    row: &'a [u8],
    tile_bytes: usize,
    next: usize,
}

impl<'a> Iterator for RowTiles<'a> {
    type Item = &'a [u8];

    fn next(&mut self) -> Option<Self::Item> {
        let start = self.next;
        if start >= self.row.len() {
            return None;
        }
        let end = start.saturating_add(self.tile_bytes).min(self.row.len());
        self.next = end;
        self.row.get(start..end)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.row.len().saturating_sub(self.next);
        let count = remaining.div_ceil(self.tile_bytes);
        (count, Some(count))
    }
}

impl ExactSizeIterator for RowTiles<'_> {}

#[derive(Debug)]
struct ArenaData {
    rows: Vec<Option<RowSlot>>,
    free_indices: Vec<u64>,
    buckets: HashMap<u64, Vec<u64>>,
    metadata_leases: Vec<StorageLease>,
    hash: fn(&[u8]) -> u64,
}

#[derive(Debug)]
struct RowSlot {
    bytes: Option<Arc<Vec<u8>>>,
    references: usize,
    hash: u64,
    /// Metadata capacity remains funded while this stable row slot is reusable.
    metadata_lease: Option<StorageLease>,
    lease_groups: Vec<Option<LeaseGroup>>,
}

#[derive(Debug)]
struct LeaseGroup {
    references: usize,
    lease: StorageLease,
}

/// An exact byte-row arena. Hashes select candidate rows only; every collision
/// is resolved against the complete row bytes.
#[derive(Clone, Debug)]
pub struct ModelRowArena {
    owner: Arc<OwnerTag>,
    data: Arc<Mutex<ArenaData>>,
}

impl Default for ModelRowArena {
    fn default() -> Self {
        Self::try_with_hash(hash_row).expect("model row arena allocation")
    }
}

impl ModelRowArena {
    /// Create an empty owner-scoped arena.
    #[must_use]
    #[implements("FR-101-AC-21")]
    pub fn new() -> Self {
        Self::default()
    }

    /// Try to create an empty owner-scoped arena without aborting on allocation
    /// refusal. Optional packed storage should decline when this returns an
    /// error and keep the native representation.
    pub fn try_new() -> Result<Self, ModelRowError> {
        Self::try_with_hash(hash_row)
    }

    /// A conservative resident-byte estimate for one row plus an ordered
    /// one-row product key. The arena wrapper itself is accounted by its
    /// containing owner; this covers the shared allocation headers, first
    /// index buckets, row metadata and row bytes.
    #[must_use]
    pub fn one_row_storage_bytes(row_bytes: usize) -> usize {
        row_bytes
            .saturating_add(std::mem::size_of::<OwnerTag>())
            .saturating_add(std::mem::size_of::<Mutex<ArenaData>>())
            .saturating_add(std::mem::size_of::<RowSlot>())
            .saturating_add(std::mem::size_of::<Option<RowSlot>>())
            .saturating_add(std::mem::size_of::<ModelRowId>())
            .saturating_add(std::mem::size_of::<(u64, Vec<u64>)>())
            .saturating_add(std::mem::size_of::<u64>().saturating_mul(2))
            .saturating_add(std::mem::size_of::<usize>().saturating_mul(4))
            .saturating_add(256)
    }

    /// Estimate the arena's current resident allocation from retained
    /// capacities, including row bytes, index vectors, lease groups and
    /// allocator bookkeeping allowance.
    #[must_use]
    #[implements("FR-101-AC-22")]
    pub fn estimated_resident_bytes(&self) -> usize {
        let data = self
            .data
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        let mut bytes = std::mem::size_of::<Self>()
            .saturating_add(std::mem::size_of::<OwnerTag>())
            .saturating_add(std::mem::size_of::<Mutex<ArenaData>>())
            .saturating_add(
                data.rows
                    .capacity()
                    .saturating_mul(std::mem::size_of::<Option<RowSlot>>()),
            )
            .saturating_add(
                data.free_indices
                    .capacity()
                    .saturating_mul(std::mem::size_of::<u64>()),
            )
            .saturating_add(
                data.buckets
                    .capacity()
                    .saturating_mul(std::mem::size_of::<(u64, Vec<u64>)>() + 16),
            )
            .saturating_add(
                data.metadata_leases
                    .capacity()
                    .saturating_mul(std::mem::size_of::<StorageLease>()),
            );
        for indices in data.buckets.values() {
            bytes = bytes.saturating_add(
                indices
                    .capacity()
                    .saturating_mul(std::mem::size_of::<u64>()),
            );
        }
        for row in data.rows.iter().flatten() {
            bytes = bytes.saturating_add(
                row.lease_groups
                    .capacity()
                    .saturating_mul(std::mem::size_of::<Option<LeaseGroup>>()),
            );
            if let Some(payload) = &row.bytes {
                bytes = bytes
                    .saturating_add(payload.capacity())
                    .saturating_add(2 * std::mem::size_of::<usize>());
            }
        }
        bytes
    }

    fn try_with_hash(hash: fn(&[u8]) -> u64) -> Result<Self, ModelRowError> {
        let owner = Arc::try_new(OwnerTag).map_err(|_| ModelRowError::Allocation)?;
        let data = Arc::try_new(Mutex::new(ArenaData {
            rows: Vec::new(),
            free_indices: Vec::new(),
            buckets: HashMap::new(),
            metadata_leases: Vec::new(),
            hash,
        }))
        .map_err(|_| ModelRowError::Allocation)?;
        Ok(Self { owner, data })
    }

    #[cfg(test)]
    fn with_hash(hash: fn(&[u8]) -> u64) -> Self {
        Self::try_with_hash(hash).expect("model row arena allocation")
    }

    /// Intern one complete row and return its stable owner-scoped ID.
    #[implements("FR-101-AC-21")]
    pub fn intern_bytes(&self, bytes: &[u8]) -> Result<ModelRowId, ModelRowError> {
        let mut owned = Vec::new();
        owned
            .try_reserve_exact(bytes.len())
            .map_err(|_| ModelRowError::Allocation)?;
        owned.extend_from_slice(bytes);
        self.intern_owned(owned)
    }

    /// Intern one canonical row view and return its owner-scoped identity.
    ///
    /// This compile-only contract is completed when the arena adopts stable
    /// immutable row storage. Until then callers that need the existing
    /// lock-backed implementation can use [`Self::intern_bytes`].
    pub fn intern(&mut self, row: RowRef<'_>) -> Result<ModelRowId, ModelRowError> {
        let _ = row;
        Err(ModelRowError::NotImplemented)
    }

    /// Borrow a canonical row from this arena for the lifetime of this borrow.
    ///
    /// This compile-only contract is completed with stable immutable row
    /// storage; the current lock-backed arena cannot safely return a borrowed
    /// view after releasing its mutex.
    pub fn row(&self, id: ModelRowId) -> Result<RowRef<'_>, ModelRowError> {
        let _ = id;
        Err(ModelRowError::NotImplemented)
    }

    /// Test exact membership without allocating a row handle or changing the
    /// arena. Hash collisions are resolved against complete row bytes.
    #[implements("FR-101-AC-21")]
    pub fn contains(&self, bytes: &[u8]) -> Result<bool, ModelRowError> {
        let data = self
            .data
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        let hash = (data.hash)(bytes);
        Ok(data.buckets.get(&hash).is_some_and(|indices| {
            indices.iter().any(|index| {
                data.rows[*index as usize]
                    .as_ref()
                    .and_then(|row| row.bytes.as_deref())
                    .is_some_and(|stored| stored.as_slice() == bytes)
            })
        }))
    }

    /// Intern an owned complete row without copying its bytes.
    #[implements("FR-101-AC-21")]
    pub fn intern_owned(&self, bytes: Vec<u8>) -> Result<ModelRowId, ModelRowError> {
        self.intern_owned_with_lease(bytes, None)
    }

    /// Intern an owned row under one live storage lease.
    ///
    /// The lease covers row bytes and a conservative share of index metadata.
    /// Each independent storage owner retains its own lease while its returned
    /// row handles stay live; repeated interning under one owner shares one
    /// lease group.
    #[implements("FR-101-AC-21")]
    pub fn intern_owned_leased(
        &self,
        bytes: Vec<u8>,
        lease: StorageLease,
    ) -> Result<ModelRowId, ModelRowError> {
        if u64::try_from(bytes.capacity()).map_or(true, |size| size > lease.bytes()) {
            return Err(ModelRowError::InsufficientLease);
        }
        self.intern_owned_with_lease(bytes, Some(lease))
    }

    fn intern_owned_with_lease(
        &self,
        bytes: Vec<u8>,
        lease: Option<StorageLease>,
    ) -> Result<ModelRowId, ModelRowError> {
        let data = self
            .data
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        self.intern_owned_locked(data, bytes, lease)
    }

    fn intern_owned_locked(
        &self,
        mut data: MutexGuard<'_, ArenaData>,
        bytes: Vec<u8>,
        lease: Option<StorageLease>,
    ) -> Result<ModelRowId, ModelRowError> {
        let required_bytes = required_row_lease_bytes(&data, &bytes, bytes.capacity());
        if lease.as_ref().is_some_and(|lease| {
            u64::try_from(required_bytes).map_or(true, |required| lease.bytes() < required)
        }) {
            return Err(ModelRowError::InsufficientLease);
        }
        let row_bytes =
            u64::try_from(bytes.capacity()).map_err(|_| ModelRowError::InsufficientLease)?;
        let mut lease = lease;
        let hash = (data.hash)(&bytes);
        let matching_index = data.buckets.get(&hash).and_then(|indices| {
            indices.iter().copied().find(|index| {
                data.rows[*index as usize].as_ref().is_some_and(|row| {
                    row.bytes
                        .as_deref()
                        .is_some_and(|stored| stored.as_slice() == bytes.as_slice())
                })
            })
        });
        if let Some(index) = matching_index {
            let slot = data.rows[index as usize]
                .as_mut()
                .expect("matching row stays present under arena lock");
            if lease.as_ref().is_some_and(|lease| {
                slot.bytes.as_ref().is_none_or(|stored| {
                    u64::try_from(stored.capacity()).unwrap_or(u64::MAX) > lease.bytes()
                })
            }) {
                return Err(ModelRowError::InsufficientLease);
            }
            let references = slot
                .references
                .checked_add(1)
                .ok_or(ModelRowError::ReferenceOverflow)?;
            let lease_group = if let Some(lease) = lease {
                let backing_bytes = slot
                    .bytes
                    .as_ref()
                    .and_then(|stored| u64::try_from(stored.capacity()).ok())
                    .ok_or(ModelRowError::InsufficientLease)?;
                if lease.bytes() < backing_bytes {
                    return Err(ModelRowError::InsufficientLease);
                }
                Some(attach_lease_group(&mut slot.lease_groups, lease)?)
            } else {
                None
            };
            slot.references = references;
            return Ok(ModelRowId {
                owner: Arc::clone(&self.owner),
                data: Arc::clone(&self.data),
                index,
                lease_group,
            });
        }
        let reused = data.free_indices.last().copied();
        let index = if let Some(index) = reused {
            index
        } else {
            u64::try_from(data.rows.len()).map_err(|_| ModelRowError::OffsetOverflow)?
        };
        let index_usize = usize::try_from(index).map_err(|_| ModelRowError::OffsetOverflow)?;
        let mut new_bucket = if data.buckets.contains_key(&hash) {
            None
        } else {
            let mut bucket = Vec::new();
            bucket
                .try_reserve_exact(1)
                .map_err(|_| ModelRowError::Allocation)?;
            Some(bucket)
        };
        let mut lease_groups = Vec::new();
        let lease_group = if lease.is_some() {
            lease_groups
                .try_reserve_exact(1)
                .map_err(|_| ModelRowError::Allocation)?;
            Some(0)
        } else {
            None
        };
        let bytes = Arc::try_new(bytes).map_err(|_| ModelRowError::Allocation)?;

        let mut index_capacity_grew = false;
        let metadata_capacity = data.metadata_leases.capacity();
        if data.metadata_leases.try_reserve(1).is_err() {
            return Err(ModelRowError::Allocation);
        }
        index_capacity_grew |= data.metadata_leases.capacity() > metadata_capacity;

        if reused.is_none() {
            let free_capacity = data.rows.len().saturating_add(1);
            let free_indices_capacity = data.free_indices.capacity();
            if data.free_indices.try_reserve(free_capacity).is_err() {
                let capacity_grew =
                    index_capacity_grew || data.free_indices.capacity() > free_indices_capacity;
                retain_metadata_lease_after_failed_growth(
                    &mut data,
                    lease.take(),
                    row_bytes,
                    capacity_grew,
                );
                return Err(ModelRowError::Allocation);
            }
            index_capacity_grew |= data.free_indices.capacity() > free_indices_capacity;
        }

        if reused.is_none() {
            let rows_capacity = data.rows.capacity();
            if data.rows.try_reserve(1).is_err() {
                let capacity_grew = index_capacity_grew || data.rows.capacity() > rows_capacity;
                retain_metadata_lease_after_failed_growth(
                    &mut data,
                    lease.take(),
                    row_bytes,
                    capacity_grew,
                );
                return Err(ModelRowError::Allocation);
            }
            index_capacity_grew |= data.rows.capacity() > rows_capacity;
        }

        if new_bucket.is_some() {
            let buckets_capacity = data.buckets.capacity();
            if data.buckets.try_reserve(1).is_err() {
                let capacity_grew =
                    index_capacity_grew || data.buckets.capacity() > buckets_capacity;
                retain_metadata_lease_after_failed_growth(
                    &mut data,
                    lease.take(),
                    row_bytes,
                    capacity_grew,
                );
                return Err(ModelRowError::Allocation);
            }
        } else {
            let (failed, grew) = data
                .buckets
                .get_mut(&hash)
                .map(|bucket| {
                    let capacity = bucket.capacity();
                    let failed = bucket.try_reserve(1).is_err();
                    (failed, bucket.capacity() > capacity)
                })
                .unwrap_or((false, false));
            if failed {
                retain_metadata_lease_after_failed_growth(
                    &mut data,
                    lease.take(),
                    row_bytes,
                    index_capacity_grew || grew,
                );
                return Err(ModelRowError::Allocation);
            }
        }
        let row_lease = if reused.is_some() {
            let slot = data.rows[index_usize]
                .as_mut()
                .expect("free row slot stays present under arena lock");
            match lease.take() {
                None => {
                    drop(slot.metadata_lease.take());
                    None
                }
                Some(lease)
                    if lease.bytes()
                        >= u64::try_from(Self::one_row_storage_bytes(bytes.capacity()))
                            .unwrap_or(u64::MAX) =>
                {
                    drop(slot.metadata_lease.take());
                    Some(lease)
                }
                Some(lease) => {
                    let Some(mut funded_metadata) = slot.metadata_lease.take() else {
                        return Err(ModelRowError::InsufficientLease);
                    };
                    match funded_metadata.merge(lease) {
                        Ok(()) => Some(funded_metadata),
                        Err(lease) => {
                            slot.metadata_lease = Some(funded_metadata);
                            drop(lease);
                            return Err(ModelRowError::InsufficientLease);
                        }
                    }
                }
            }
        } else {
            lease.take()
        };
        if reused.is_some() {
            let popped = data.free_indices.pop();
            debug_assert_eq!(popped, reused);
        }
        if let Some(lease) = row_lease {
            lease_groups.push(Some(LeaseGroup {
                references: 1,
                lease,
            }));
        }
        let slot = RowSlot {
            bytes: Some(bytes),
            references: 1,
            hash,
            metadata_lease: None,
            lease_groups,
        };
        if index_usize == data.rows.len() {
            data.rows.push(Some(slot));
        } else {
            data.rows[index_usize] = Some(slot);
        }
        let bucket = if let Some(bucket) = data.buckets.get_mut(&hash) {
            bucket
        } else {
            data.buckets
                .insert(hash, new_bucket.take().expect("new bucket was reserved"));
            data.buckets.get_mut(&hash).expect("inserted bucket")
        };
        bucket.push(index);
        Ok(ModelRowId {
            owner: Arc::clone(&self.owner),
            data: Arc::clone(&self.data),
            index,
            lease_group,
        })
    }

    /// Borrow an exact row through an owner-checked ID while its storage lease
    /// remains live.
    #[implements("FR-101-AC-21")]
    pub fn with_row<R>(
        &self,
        id: &ModelRowId,
        use_row: impl FnOnce(&[u8]) -> R,
    ) -> Result<R, ModelRowError> {
        if !id.belongs_to(&self.owner) || !Arc::ptr_eq(&id.data, &self.data) {
            return Err(ModelRowError::WrongOwner);
        }
        let data = self
            .data
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        let bytes = data
            .rows
            .get(usize::try_from(id.index).map_err(|_| ModelRowError::UnknownRow)?)
            .and_then(Option::as_ref)
            .and_then(|row| row.bytes.as_ref())
            .cloned()
            .ok_or(ModelRowError::UnknownRow)?;
        drop(data);
        Ok(use_row(bytes.as_slice()))
    }

    /// Borrow a row as bounded contiguous tiles without copying its bytes.
    ///
    /// The backing row and its storage lease remain live until `use_tiles`
    /// returns. A zero tile size is rejected instead of producing an
    /// unbounded iterator.
    #[implements("FR-101-AC-21")]
    pub fn with_row_tiles<R>(
        &self,
        id: &ModelRowId,
        tile_bytes: usize,
        use_tiles: impl FnOnce(RowTiles<'_>) -> R,
    ) -> Result<R, ModelRowError> {
        if tile_bytes == 0 {
            return Err(ModelRowError::EmptyTile);
        }
        self.with_row(id, |row| {
            use_tiles(RowTiles {
                row,
                tile_bytes,
                next: 0,
            })
        })
    }

    /// Compare row identity across owners by complete structural bytes.
    #[implements("FR-101-AC-21")]
    pub fn structurally_eq(
        &self,
        left: &ModelRowId,
        other: &Self,
        right: &ModelRowId,
    ) -> Result<bool, ModelRowError> {
        if !left.belongs_to(&self.owner)
            || !Arc::ptr_eq(&left.data, &self.data)
            || !right.belongs_to(&other.owner)
            || !Arc::ptr_eq(&right.data, &other.data)
        {
            return Err(ModelRowError::WrongOwner);
        }
        if Arc::ptr_eq(&self.data, &other.data) {
            return Ok(left == right);
        }
        let left_first = Arc::as_ptr(&self.data) as usize <= Arc::as_ptr(&other.data) as usize;
        if left_first {
            let left_data = self
                .data
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            let right_data = other
                .data
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            compare_locked_rows(&left_data, left, &right_data, right)
        } else {
            let right_data = other
                .data
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            let left_data = self
                .data
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            compare_locked_rows(&left_data, left, &right_data, right)
        }
    }

    fn owns(&self, id: &ModelRowId) -> bool {
        id.belongs_to(&self.owner)
    }
}

fn required_row_lease_bytes(data: &ArenaData, bytes: &[u8], row_bytes: usize) -> usize {
    let hash = (data.hash)(bytes);
    if let Some(index) = data.buckets.get(&hash).and_then(|indices| {
        indices.iter().copied().find(|index| {
            data.rows[*index as usize].as_ref().is_some_and(|row| {
                row.bytes
                    .as_deref()
                    .is_some_and(|stored| stored.as_slice() == bytes)
            })
        })
    }) {
        return data.rows[index as usize].as_ref().map_or(row_bytes, |row| {
            let backing_bytes = row
                .bytes
                .as_ref()
                .map_or(row_bytes, |stored| stored.capacity());
            ModelRowArena::one_row_storage_bytes(backing_bytes)
        });
    }

    let reused = data.free_indices.last().copied();
    let free_capacity = data.rows.len().saturating_add(1);
    let metadata_growth = data.metadata_leases.len().saturating_add(1)
        > data.metadata_leases.capacity()
        || (reused.is_none()
            && data
                .free_indices
                .len()
                .checked_add(free_capacity)
                .is_none_or(|needed| needed > data.free_indices.capacity()))
        || (reused.is_none() && data.rows.len().saturating_add(1) > data.rows.capacity())
        || if let Some(bucket) = data.buckets.get(&hash) {
            bucket.len().saturating_add(1) > bucket.capacity()
        } else {
            data.buckets.len().saturating_add(1) > data.buckets.capacity()
        };
    let retained_slot_metadata = reused
        .and_then(|index| data.rows.get(index as usize))
        .and_then(Option::as_ref)
        .is_some_and(|slot| slot.metadata_lease.is_some());
    if retained_slot_metadata && !metadata_growth {
        row_bytes
    } else {
        ModelRowArena::one_row_storage_bytes(row_bytes)
    }
}

fn retain_metadata_lease_after_failed_growth(
    data: &mut ArenaData,
    lease: Option<StorageLease>,
    row_bytes: u64,
    capacity_grew: bool,
) {
    if capacity_grew {
        if data.buckets.is_empty() {
            data.rows.clear();
            data.rows.shrink_to_fit();
            data.free_indices.clear();
            data.free_indices.shrink_to_fit();
            data.buckets.clear();
            data.buckets.shrink_to_fit();
            data.metadata_leases.clear();
            data.metadata_leases.shrink_to_fit();
            return;
        }
        if let Some(mut lease) = lease {
            let metadata_bytes = lease.bytes().saturating_sub(row_bytes);
            let _ = lease.resize(metadata_bytes);
            if metadata_bytes == 0 {
                return;
            }
            // `metadata_leases` reserved one slot before any other persistent
            // capacity growth, so this cannot allocate while handling failure.
            data.metadata_leases.push(lease);
        }
    }
}

fn attach_lease_group(
    groups: &mut Vec<Option<LeaseGroup>>,
    mut lease: StorageLease,
) -> Result<usize, ModelRowError> {
    for (index, candidate) in groups.iter_mut().enumerate() {
        let Some(group) = candidate.as_mut() else {
            continue;
        };
        let references = group
            .references
            .checked_add(1)
            .ok_or(ModelRowError::ReferenceOverflow)?;
        let retained_bytes = group.lease.bytes();
        match group.lease.merge(lease) {
            Ok(()) => {
                let _ = group.lease.resize(retained_bytes);
                group.references = references;
                return Ok(index);
            }
            Err(returned) => lease = returned,
        }
    }

    if let Some(index) = groups.iter().position(Option::is_none) {
        groups[index] = Some(LeaseGroup {
            references: 1,
            lease,
        });
        return Ok(index);
    }
    groups
        .try_reserve_exact(1)
        .map_err(|_| ModelRowError::Allocation)?;
    let index = groups.len();
    groups.push(Some(LeaseGroup {
        references: 1,
        lease,
    }));
    Ok(index)
}

fn compare_locked_rows(
    left_data: &ArenaData,
    left: &ModelRowId,
    right_data: &ArenaData,
    right: &ModelRowId,
) -> Result<bool, ModelRowError> {
    let left = left_data
        .rows
        .get(usize::try_from(left.index).map_err(|_| ModelRowError::UnknownRow)?)
        .and_then(Option::as_ref)
        .ok_or(ModelRowError::UnknownRow)?;
    let right = right_data
        .rows
        .get(usize::try_from(right.index).map_err(|_| ModelRowError::UnknownRow)?)
        .and_then(Option::as_ref)
        .ok_or(ModelRowError::UnknownRow)?;
    Ok(left.bytes.as_deref() == right.bytes.as_deref())
}

/// An ordered product of model rows under one owning arena.
#[derive(Debug)]
pub struct ProductKey {
    owner: Arc<OwnerTag>,
    schema: Vec<u8>,
    rows: Vec<ModelRowId>,
}

impl ProductKey {
    /// Build an ordered product key from rows owned by `arena`.
    #[implements("FR-101-AC-21")]
    pub fn new(arena: &ModelRowArena, rows: Vec<ModelRowId>) -> Result<Self, ModelRowError> {
        Self::new_scoped(arena, rows, Vec::new())
    }

    /// Build an ordered product key with an exact checked-layout identity.
    /// Cross-owner equality requires both this identity and every row to match.
    #[implements("FR-101-AC-21")]
    pub fn new_scoped(
        arena: &ModelRowArena,
        rows: Vec<ModelRowId>,
        schema: Vec<u8>,
    ) -> Result<Self, ModelRowError> {
        if rows.iter().any(|row| !arena.owns(row)) {
            return Err(ModelRowError::WrongOwner);
        }
        Ok(Self {
            owner: Arc::clone(&arena.owner),
            schema,
            rows,
        })
    }

    /// The ordered row handles in this product key.
    #[must_use]
    #[implements("FR-101-AC-21")]
    pub fn rows(&self) -> &[ModelRowId] {
        &self.rows
    }

    /// Compare product keys across owners by exact component rows.
    #[implements("FR-101-AC-21")]
    pub fn structurally_eq(
        &self,
        left_arena: &ModelRowArena,
        other: &Self,
        right_arena: &ModelRowArena,
    ) -> Result<bool, ModelRowError> {
        if !Arc::ptr_eq(&self.owner, &left_arena.owner)
            || !Arc::ptr_eq(&other.owner, &right_arena.owner)
        {
            return Err(ModelRowError::WrongOwner);
        }
        if self.schema != other.schema {
            return Ok(false);
        }
        if self.rows.len() != other.rows.len() {
            return Ok(false);
        }
        for (left, right) in self.rows.iter().zip(other.rows.iter()) {
            if !left_arena.structurally_eq(left, right_arena, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn hash_row(bytes: &[u8]) -> u64 {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    bytes.hash(&mut hasher);
    hasher.finish()
}

#[cfg(test)]
mod tests {
    use super::{
        ModelRowArena, ModelRowError, ModelRowId, ProductKey, RowRef, RowSchema, SchemaRows,
    };
    use crate::row_view::RowSchemaId;

    // Fixed inline test rows only. Production segment ownership is separate.
    struct InlineRows(ModelRowArena, RowSchema);

    impl SchemaRows for InlineRows {
        fn schema(&self) -> RowSchema {
            self.1
        }

        fn intern_row(&mut self, row: RowRef<'_>) -> Result<ModelRowId, ModelRowError> {
            if row.schema() != self.schema() {
                return Err(ModelRowError::WrongSchema);
            }
            self.0.intern_bytes(row.bytes())
        }

        fn with_row_view<R>(
            &self,
            id: &ModelRowId,
            visit: impl FnOnce(RowRef<'_>) -> R,
        ) -> Result<R, ModelRowError> {
            self.0.with_row(id, |bytes| {
                RowRef::try_from_bytes(bytes, self.schema())
                    .map(visit)
                    .map_err(|_| ModelRowError::InvalidSchema)
            })?
        }

        fn equivalent(
            &self,
            left: &ModelRowId,
            other: &Self,
            right: &ModelRowId,
        ) -> Result<bool, ModelRowError> {
            if self.schema() != other.schema() {
                return Err(ModelRowError::WrongSchema);
            }
            self.0.structurally_eq(left, &other.0, right)
        }
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn schema_rows_validate_each_owner_before_borrowing() {
        let schema = RowSchema::new(RowSchemaId(1), 1, 1);
        let mut left = InlineRows(ModelRowArena::new(), schema);
        let mut right = InlineRows(ModelRowArena::new(), schema);
        let row = RowRef::try_from_bytes(&[1], schema).unwrap();
        let a = left.intern_row(row).unwrap();
        let b = right.intern_row(row).unwrap();
        assert!(left.equivalent(&a, &right, &b).unwrap());
        assert_eq!(
            left.with_row_view(&b, |_| ()),
            Err(ModelRowError::WrongOwner)
        );
        let alien = RowRef::try_from_bytes(&[1], RowSchema::new(RowSchemaId(2), 1, 1)).unwrap();
        assert_eq!(left.intern_row(alien), Err(ModelRowError::WrongSchema));
    }
    use filament_exact::{StorageBudget, StorageClass};
    use ix_trace_rs::trace;

    #[trace("FR-101-AC-21")]
    #[test]
    fn row_ids_are_owner_scoped_and_collisions_compare_full_rows() {
        let left = ModelRowArena::with_hash(|_| 0);
        let right = ModelRowArena::with_hash(|_| 0);
        let left_a = left.intern_bytes(b"a").expect("row allocation");
        let left_a_again = left.intern_bytes(b"a").expect("same exact row");
        let left_b = left
            .intern_bytes(b"b")
            .expect("collision is a distinct row");
        let right_a = right.intern_bytes(b"a").expect("other owner's row");

        assert_eq!(left_a, left_a_again);
        assert!(left.contains(b"a").expect("membership query"));
        assert!(!left.contains(b"absent").expect("membership query"));
        assert_ne!(left_a, right_a);
        assert_ne!(left_a, left_b);
        assert!(left
            .structurally_eq(&left_a, &right, &right_a)
            .expect("cross-owner structural compare"));
        assert!(!left
            .structurally_eq(&left_b, &right, &right_a)
            .expect("different exact bytes stay distinct"));
        assert_eq!(
            right.with_row(&left_a, |_| ()),
            Err(ModelRowError::WrongOwner)
        );
        assert_eq!(
            left.structurally_eq(&right_a, &left, &left_a),
            Err(ModelRowError::WrongOwner),
            "same-arena comparison still validates both supplied handles"
        );
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn row_tiles_are_bounded_and_cover_the_exact_row() {
        let arena = ModelRowArena::new();
        let id = arena.intern_bytes(b"abcdefghij").expect("row allocation");
        let tiles = arena
            .with_row_tiles(&id, 4, |tiles| {
                assert_eq!(tiles.len(), 3);
                tiles.map(<[u8]>::to_vec).collect::<Vec<_>>()
            })
            .expect("row is live");
        assert_eq!(tiles, [b"abcd".to_vec(), b"efgh".to_vec(), b"ij".to_vec()]);
        assert_eq!(
            arena.with_row_tiles(&id, 0, |_| ()),
            Err(ModelRowError::EmptyTile)
        );
    }

    #[trace("FR-101-AC-22")]
    #[test]
    fn resident_estimate_tracks_retained_row_and_index_capacity() {
        let arena = ModelRowArena::new();
        let empty = arena.estimated_resident_bytes();
        let _row = arena
            .intern_bytes(&[0x5a; 128])
            .expect("row allocation succeeds");
        let populated = arena.estimated_resident_bytes();
        assert!(populated >= empty + 128);
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn product_keys_preserve_order_and_compare_rows_across_owners() {
        let left = ModelRowArena::new();
        let right = ModelRowArena::new();
        let left_a = left.intern_bytes(b"a").expect("row allocation");
        let left_b = left.intern_bytes(b"b").expect("row allocation");
        let right_a = right.intern_bytes(b"a").expect("row allocation");
        let right_b = right.intern_bytes(b"b").expect("row allocation");
        let left_key =
            ProductKey::new(&left, vec![left_a.clone(), left_b.clone()]).expect("one owner");
        let right_key =
            ProductKey::new(&right, vec![right_a.clone(), right_b.clone()]).expect("one owner");
        let reversed = ProductKey::new(&right, vec![right_b, right_a]).expect("one owner");
        assert!(left_key
            .structurally_eq(&left, &right_key, &right)
            .expect("cross-owner product compare"));
        assert!(!left_key
            .structurally_eq(&left, &reversed, &right)
            .expect("product component order is identity"));
        assert!(matches!(
            ProductKey::new(&right, vec![left_a]),
            Err(ModelRowError::WrongOwner)
        ));
        assert_eq!(left_key.rows(), &[left_key.rows()[0].clone(), left_b]);
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn product_keys_require_equal_checked_layout_identity() {
        let left = ModelRowArena::new();
        let right = ModelRowArena::new();
        let left_row = left.intern_bytes(b"same row").expect("row allocation");
        let right_row = right.intern_bytes(b"same row").expect("row allocation");
        let left_key =
            ProductKey::new_scoped(&left, vec![left_row], b"schema-a".to_vec()).expect("one owner");
        let same_schema =
            ProductKey::new_scoped(&right, vec![right_row.clone()], b"schema-a".to_vec())
                .expect("one owner");
        let other_schema = ProductKey::new_scoped(&right, vec![right_row], b"schema-b".to_vec())
            .expect("one owner");
        assert!(left_key
            .structurally_eq(&left, &same_schema, &right)
            .expect("same schema compares across owners"));
        assert!(!left_key
            .structurally_eq(&left, &other_schema, &right)
            .expect("different schema is a distinct product key"));
    }

    #[trace("FSpec-FR-418-AC-15")]
    #[test]
    fn row_lease_is_retained_once_and_released_with_the_arena() {
        let row_charge =
            u64::try_from(ModelRowArena::one_row_storage_bytes(3)).expect("row charge fits");
        let budget = StorageBudget::new(StorageClass::Workspace, row_charge * 2);
        let arena = ModelRowArena::new();
        let row = arena
            .intern_owned_leased(
                b"row".to_vec(),
                budget.reserve(row_charge).expect("row lease"),
            )
            .expect("leased row");
        let duplicate = arena
            .intern_owned_leased(
                b"row".to_vec(),
                budget.reserve(row_charge).expect("duplicate lease"),
            )
            .expect("same row id");
        assert_eq!(row, duplicate);
        assert_eq!(
            budget.live(),
            row_charge,
            "duplicate rows retain one row lease"
        );
        drop(arena);
        assert_eq!(
            budget.live(),
            row_charge,
            "a live row handle owns its lease"
        );
        drop(row);
        drop(duplicate);
        assert_eq!(
            budget.live(),
            0,
            "dropping the final handle releases its row"
        );
    }

    #[trace("FR-418-AC-15", "FR-101-AC-21")]
    #[test]
    fn duplicate_rows_keep_independent_budget_leases_with_their_handles() {
        let first_charge =
            u64::try_from(ModelRowArena::one_row_storage_bytes(3)).expect("row charge fits");
        let first_budget = StorageBudget::new(StorageClass::Workspace, first_charge);
        let second_budget = StorageBudget::new(StorageClass::Workspace, first_charge);
        let arena = ModelRowArena::new();
        let first = arena
            .intern_owned_leased(
                b"row".to_vec(),
                first_budget.reserve(first_charge).expect("first row lease"),
            )
            .expect("first leased row");
        let second = arena
            .intern_owned_leased(
                b"row".to_vec(),
                second_budget
                    .reserve(first_charge)
                    .expect("second row lease"),
            )
            .expect("duplicate row has an independent lease");

        assert_eq!(first, second);
        assert_eq!(first_budget.live(), first_charge);
        assert_eq!(second_budget.live(), first_charge);

        drop(first);
        assert_eq!(first_budget.live(), 0);
        assert_eq!(second_budget.live(), first_charge);
        assert_eq!(
            arena.with_row(&second, |bytes| bytes.to_vec()),
            Ok(b"row".to_vec())
        );

        drop(second);
        assert_eq!(second_budget.live(), 0);
    }

    #[trace("FR-418-AC-15", "FR-101-AC-21")]
    #[test]
    fn duplicate_row_requires_a_lease_for_the_existing_backing_capacity() {
        let first_charge = u64::try_from(ModelRowArena::one_row_storage_bytes(4_096))
            .expect("large row charge fits");
        let first_budget = StorageBudget::new(StorageClass::Workspace, first_charge);
        let second_budget = StorageBudget::new(StorageClass::Workspace, 8_192);
        let arena = ModelRowArena::new();
        let mut larger = Vec::with_capacity(4_096);
        larger.extend_from_slice(b"row");
        let first = arena
            .intern_owned_leased(
                larger,
                first_budget
                    .reserve(first_charge)
                    .expect("large backing lease"),
            )
            .expect("large row");
        let duplicate = arena.intern_owned_leased(
            b"row".to_vec(),
            second_budget.reserve(3).expect("small duplicate lease"),
        );

        assert!(matches!(duplicate, Err(ModelRowError::InsufficientLease)));
        assert_eq!(second_budget.live(), 0);
        assert_eq!(first_budget.live(), first_charge);
        assert_eq!(
            arena.with_row(&first, |bytes| bytes.to_vec()),
            Ok(b"row".to_vec())
        );
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn released_row_offsets_return_to_the_free_queue() {
        let arena = ModelRowArena::new();
        let first = arena.intern_bytes(b"first").expect("row allocation");
        let offset = first.offset();
        drop(first);
        let reused = arena.intern_bytes(b"second").expect("row allocation");
        assert_eq!(reused.offset(), offset);
        assert_eq!(
            arena.with_row(&reused, |bytes| bytes.to_vec()),
            Ok(b"second".to_vec())
        );
    }

    #[trace("FR-418-AC-15", "FR-101-AC-21")]
    #[test]
    fn duplicate_row_keeps_a_full_lease_per_storage_owner() {
        let row_charge = u64::try_from(ModelRowArena::one_row_storage_bytes(b"same row".len()))
            .expect("row charge fits");
        let first_budget = StorageBudget::new(StorageClass::Workspace, row_charge);
        let second_budget = StorageBudget::new(StorageClass::Workspace, row_charge);
        let arena = ModelRowArena::new();
        let first = arena
            .intern_owned_leased(
                b"same row".to_vec(),
                first_budget
                    .reserve(row_charge)
                    .expect("first owner row lease"),
            )
            .expect("first owner row");
        let second = arena
            .intern_owned_leased(
                b"same row".to_vec(),
                second_budget
                    .reserve(row_charge)
                    .expect("second owner duplicate lease"),
            )
            .expect("second owner shares the exact row");
        assert_eq!(first, second);
        assert_eq!(first_budget.live(), row_charge);
        assert_eq!(second_budget.live(), row_charge);

        drop(first);
        assert_eq!(
            first_budget.live(),
            0,
            "the prior owner's lease follows its last handle"
        );
        assert_eq!(second_budget.live(), row_charge);
        assert_eq!(
            arena.with_row(&second, |bytes| bytes.to_vec()),
            Ok(b"same row".to_vec())
        );

        drop(second);
        assert_eq!(second_budget.live(), 0);
    }

    #[trace("FR-418-AC-15", "FR-101-AC-21")]
    #[test]
    fn newer_duplicate_can_drop_before_the_original_owner() {
        let row_charge = u64::try_from(ModelRowArena::one_row_storage_bytes(b"same row".len()))
            .expect("row charge fits");
        let first_budget = StorageBudget::new(StorageClass::Workspace, row_charge);
        let second_budget = StorageBudget::new(StorageClass::Workspace, row_charge);
        let arena = ModelRowArena::new();
        let first = arena
            .intern_owned_leased(
                b"same row".to_vec(),
                first_budget.reserve(row_charge).expect("first row charge"),
            )
            .expect("first row");
        let second = arena
            .intern_owned_leased(
                b"same row".to_vec(),
                second_budget
                    .reserve(row_charge)
                    .expect("second row charge"),
            )
            .expect("duplicate row");

        drop(second);
        assert_eq!(second_budget.live(), 0);
        assert_eq!(first_budget.live(), row_charge);
        assert_eq!(
            arena.with_row(&first, |bytes| bytes.to_vec()),
            Ok(b"same row".to_vec())
        );

        drop(first);
        assert_eq!(first_budget.live(), 0);
    }

    #[trace("FR-418-AC-15", "FR-101-AC-21")]
    #[test]
    fn same_budget_tombstone_reuses_metadata_without_double_reserving() {
        let row_capacity = u64::try_from(b"first".len()).expect("row capacity fits");
        let row_charge = u64::try_from(ModelRowArena::one_row_storage_bytes(
            usize::try_from(row_capacity).expect("row capacity fits usize"),
        ))
        .expect("row charge fits");
        let retained_metadata = row_charge - row_capacity;
        let first_budget = StorageBudget::new(StorageClass::Workspace, row_charge);
        let keepalive_budget = StorageBudget::new(StorageClass::Workspace, row_charge);
        let arena = ModelRowArena::new();
        let first = arena
            .intern_owned_leased(
                b"first".to_vec(),
                first_budget
                    .reserve(row_charge)
                    .expect("initial row charge"),
            )
            .expect("first row");
        let offset = first.offset();
        let keepalive = arena
            .intern_owned_leased(
                b"other".to_vec(),
                keepalive_budget
                    .reserve(row_charge)
                    .expect("keepalive row charge"),
            )
            .expect("keepalive row");
        drop(first);
        assert_eq!(first_budget.live(), retained_metadata);
        let replacement = arena
            .intern_owned_leased(
                b"third".to_vec(),
                first_budget
                    .reserve(u64::try_from(b"third".len()).expect("row bytes fit"))
                    .expect("remaining row-byte capacity"),
            )
            .expect("funded tombstone reuse");
        assert_eq!(replacement.offset(), offset);
        assert_eq!(first_budget.live(), row_charge);
        assert_eq!(
            arena.with_row(&replacement, |bytes| bytes.to_vec()),
            Ok(b"third".to_vec())
        );
        drop(replacement);
        assert_eq!(
            first_budget.live(),
            retained_metadata,
            "dropping a reused row keeps the already funded slot metadata"
        );
        drop(keepalive);
        assert_eq!(first_budget.live(), 0);
        assert_eq!(keepalive_budget.live(), 0);
    }

    #[trace("FR-418-AC-15", "FR-101-AC-21")]
    #[test]
    fn tombstone_metadata_is_reused_with_an_independent_budget() {
        const CHARGE: u64 = 1_024;
        let first_budget = StorageBudget::new(StorageClass::Workspace, CHARGE);
        let second_budget = StorageBudget::new(StorageClass::Workspace, CHARGE * 3);
        let arena = ModelRowArena::new();
        let first = arena
            .intern_owned_leased(
                b"first".to_vec(),
                first_budget.reserve(CHARGE).expect("first row charge"),
            )
            .expect("first row");
        let offset = first.offset();
        let second = arena
            .intern_owned_leased(
                b"second".to_vec(),
                second_budget.reserve(CHARGE).expect("second row charge"),
            )
            .expect("second row");
        let metadata_charge =
            u64::try_from(ModelRowArena::one_row_storage_bytes(0)).expect("metadata charge fits");
        drop(first);
        assert_eq!(first_budget.live(), metadata_charge);
        let second_row_bytes = u64::try_from(b"third".len()).expect("row size fits");
        let refused = arena.intern_owned_leased(
            b"third".to_vec(),
            second_budget
                .reserve(second_row_bytes)
                .expect("row-only reservation is available to the second owner"),
        );
        assert!(matches!(refused, Err(ModelRowError::InsufficientLease)));
        assert_eq!(first_budget.live(), metadata_charge);
        assert_eq!(second_budget.live(), CHARGE);
        let replacement = arena
            .intern_owned_leased(
                b"third".to_vec(),
                second_budget
                    .reserve(CHARGE)
                    .expect("replacement row charge"),
            )
            .expect("reuse funded tombstone");
        assert_eq!(replacement.offset(), offset);
        assert_eq!(first_budget.live(), 0, "new owner replaces old slot lease");
        assert_eq!(
            arena.with_row(&replacement, |bytes| bytes.to_vec()),
            Ok(b"third".to_vec())
        );
        drop(second);
        drop(replacement);
        assert_eq!(second_budget.live(), 0);
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn row_callback_can_clone_its_live_handle() {
        let arena = ModelRowArena::new();
        let row = arena.intern_bytes(b"row").expect("row allocation");
        let clone = arena
            .with_row(&row, |_| row.clone())
            .expect("callback runs without the arena lock");
        assert_eq!(row, clone);
        assert_eq!(
            arena.with_row(&clone, |bytes| bytes.to_vec()),
            Ok(b"row".to_vec())
        );
    }
}
