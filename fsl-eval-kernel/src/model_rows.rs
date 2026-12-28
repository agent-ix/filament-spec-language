// SPDX-License-Identifier: AGPL-3.0-or-later
//! Owner-scoped exact model rows and product keys.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::Mutex;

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
        if let Some(group_index) = self.lease_group {
            let Some(group) = row.lease_groups[group_index].as_mut() else {
                return;
            };
            group.references -= 1;
            if group.references == 0 {
                row.lease_groups[group_index] = None;
            }
        }
        if row.references != 0 {
            return;
        }
        let Some(row) = data.rows[index].as_mut() else {
            return;
        };
        let hash = row.hash;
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
    /// The supplied lease is smaller than the owned row.
    InsufficientLease,
    /// A product key contains a row from a different owner.
    WrongOwner,
    /// A row handle is not live in the named arena.
    UnknownRow,
}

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
    /// Row-index metadata survives payload deletion while its stable slot or
    /// arena capacity remains allocated.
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
    pub fn intern(&self, bytes: &[u8]) -> Result<ModelRowId, ModelRowError> {
        let mut owned = Vec::new();
        owned
            .try_reserve_exact(bytes.len())
            .map_err(|_| ModelRowError::Allocation)?;
        owned.extend_from_slice(bytes);
        self.intern_owned(owned)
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
    /// The lease must cover the row buffer capacity. Each independent storage
    /// owner retains its row-byte lease while its returned row handles stay
    /// live. The remaining lease covers index metadata until its stable slot
    /// is reclaimed; repeated interning under one owner shares the row lease.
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
        let row_bytes =
            u64::try_from(bytes.capacity()).map_err(|_| ModelRowError::InsufficientLease)?;
        let (lease, metadata_lease) = if let Some(mut metadata_lease) = lease {
            let row_lease = metadata_lease
                .split(row_bytes)
                .ok_or(ModelRowError::InsufficientLease)?;
            let metadata_lease = (metadata_lease.bytes() > 0).then_some(metadata_lease);
            (Some(row_lease), metadata_lease)
        } else {
            (None, None)
        };
        let mut data = self
            .data
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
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
        let lease_group = if let Some(lease) = lease {
            lease_groups
                .try_reserve_exact(1)
                .map_err(|_| ModelRowError::Allocation)?;
            lease_groups.push(Some(LeaseGroup {
                references: 1,
                lease,
            }));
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

        let free_capacity = data.rows.len().saturating_add(1);
        let free_indices_capacity = data.free_indices.capacity();
        if data.free_indices.try_reserve(free_capacity).is_err() {
            let capacity_grew =
                index_capacity_grew || data.free_indices.capacity() > free_indices_capacity;
            retain_metadata_lease_after_failed_growth(
                &mut data,
                metadata_lease.take(),
                capacity_grew,
            );
            return Err(ModelRowError::Allocation);
        }
        index_capacity_grew |= data.free_indices.capacity() > free_indices_capacity;

        if reused.is_none() {
            let rows_capacity = data.rows.capacity();
            if data.rows.try_reserve(1).is_err() {
                let capacity_grew = index_capacity_grew || data.rows.capacity() > rows_capacity;
                retain_metadata_lease_after_failed_growth(
                    &mut data,
                    metadata_lease.take(),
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
                    metadata_lease.take(),
                    capacity_grew,
                );
                return Err(ModelRowError::Allocation);
            }
            index_capacity_grew |= data.buckets.capacity() > buckets_capacity;
        } else {
            let (failed, bucket_capacity_grew) = data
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
                    metadata_lease.take(),
                    index_capacity_grew || bucket_capacity_grew,
                );
                return Err(ModelRowError::Allocation);
            }
        }
        if reused.is_some() {
            let popped = data.free_indices.pop();
            debug_assert_eq!(popped, reused);
        }
        let slot = RowSlot {
            bytes: Some(bytes),
            references: 1,
            hash,
            metadata_lease: None,
            lease_groups,
        };
        let retained_metadata_lease = if reused.is_some() {
            data.rows[index_usize]
                .as_mut()
                .and_then(|slot| slot.metadata_lease.take())
        } else {
            None
        };
        let slot = RowSlot {
            metadata_lease: metadata_lease.take().or(retained_metadata_lease),
            ..slot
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

    /// Compare row identity across owners by complete structural bytes.
    #[implements("FR-101-AC-21")]
    pub fn structurally_eq(
        &self,
        left: &ModelRowId,
        other: &Self,
        right: &ModelRowId,
    ) -> Result<bool, ModelRowError> {
        if Arc::ptr_eq(&self.data, &other.data) {
            return Ok(left == right);
        }
        if !left.belongs_to(&self.owner)
            || !Arc::ptr_eq(&left.data, &self.data)
            || !right.belongs_to(&other.owner)
            || !Arc::ptr_eq(&right.data, &other.data)
        {
            return Err(ModelRowError::WrongOwner);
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

fn retain_metadata_lease_after_failed_growth(
    data: &mut ArenaData,
    lease: Option<StorageLease>,
    capacity_grew: bool,
) {
    if capacity_grew {
        if let Some(lease) = lease {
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
    rows: Vec<ModelRowId>,
}

impl ProductKey {
    /// Build an ordered product key from rows owned by `arena`.
    #[implements("FR-101-AC-21")]
    pub fn new(arena: &ModelRowArena, rows: Vec<ModelRowId>) -> Result<Self, ModelRowError> {
        if rows.iter().any(|row| !arena.owns(row)) {
            return Err(ModelRowError::WrongOwner);
        }
        Ok(Self {
            owner: Arc::clone(&arena.owner),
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
    use super::{ModelRowArena, ModelRowError, ProductKey};
    use filament_exact::{StorageBudget, StorageClass};
    use ix_trace_rs::trace;

    #[trace("FR-101-AC-21")]
    #[test]
    fn row_ids_are_owner_scoped_and_collisions_compare_full_rows() {
        let left = ModelRowArena::with_hash(|_| 0);
        let right = ModelRowArena::with_hash(|_| 0);
        let left_a = left.intern(b"a").expect("row allocation");
        let left_a_again = left.intern(b"a").expect("same exact row");
        let left_b = left.intern(b"b").expect("collision is a distinct row");
        let right_a = right.intern(b"a").expect("other owner's row");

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
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn product_keys_preserve_order_and_compare_rows_across_owners() {
        let left = ModelRowArena::new();
        let right = ModelRowArena::new();
        let left_a = left.intern(b"a").expect("row allocation");
        let left_b = left.intern(b"b").expect("row allocation");
        let right_a = right.intern(b"a").expect("row allocation");
        let right_b = right.intern(b"b").expect("row allocation");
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

    #[trace("FSpec-FR-418-AC-15")]
    #[test]
    fn row_lease_is_retained_once_and_released_with_the_arena() {
        let budget = StorageBudget::new(StorageClass::Workspace, 32);
        let arena = ModelRowArena::new();
        let row = arena
            .intern_owned_leased(b"row".to_vec(), budget.reserve(3).expect("row lease"))
            .expect("leased row");
        let duplicate = arena
            .intern_owned_leased(b"row".to_vec(), budget.reserve(3).expect("duplicate lease"))
            .expect("same row id");
        assert_eq!(row, duplicate);
        assert_eq!(budget.live(), 3, "duplicate rows retain one lease");
        drop(arena);
        assert_eq!(budget.live(), 3, "a live row handle owns its lease");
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
        let first_budget = StorageBudget::new(StorageClass::Workspace, 32);
        let second_budget = StorageBudget::new(StorageClass::Workspace, 32);
        let arena = ModelRowArena::new();
        let first = arena
            .intern_owned_leased(
                b"row".to_vec(),
                first_budget.reserve(3).expect("first row lease"),
            )
            .expect("first leased row");
        let second = arena
            .intern_owned_leased(
                b"row".to_vec(),
                second_budget.reserve(3).expect("second row lease"),
            )
            .expect("duplicate row has an independent lease");

        assert_eq!(first, second);
        assert_eq!(first_budget.live(), 3);
        assert_eq!(second_budget.live(), 3);

        drop(first);
        assert_eq!(first_budget.live(), 0);
        assert_eq!(second_budget.live(), 3);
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
        let first_budget = StorageBudget::new(StorageClass::Workspace, 8_192);
        let second_budget = StorageBudget::new(StorageClass::Workspace, 8_192);
        let arena = ModelRowArena::new();
        let mut larger = Vec::with_capacity(4_096);
        larger.extend_from_slice(b"row");
        let first = arena
            .intern_owned_leased(
                larger,
                first_budget.reserve(4_096).expect("large backing lease"),
            )
            .expect("large row");
        let duplicate = arena.intern_owned_leased(
            b"row".to_vec(),
            second_budget.reserve(3).expect("small duplicate lease"),
        );

        assert!(matches!(duplicate, Err(ModelRowError::InsufficientLease)));
        assert_eq!(second_budget.live(), 0);
        assert_eq!(first_budget.live(), 4_096);
        assert_eq!(
            arena.with_row(&first, |bytes| bytes.to_vec()),
            Ok(b"row".to_vec())
        );
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn released_row_offsets_return_to_the_free_queue() {
        let arena = ModelRowArena::new();
        let first = arena.intern(b"first").expect("row allocation");
        let offset = first.offset();
        drop(first);
        let reused = arena.intern(b"second").expect("row allocation");
        assert_eq!(reused.offset(), offset);
        assert_eq!(
            arena.with_row(&reused, |bytes| bytes.to_vec()),
            Ok(b"second".to_vec())
        );
    }

    #[trace("FR-418-AC-15", "FR-101-AC-21")]
    #[test]
    fn row_metadata_lease_survives_until_its_stable_slot_is_released() {
        const CHARGE: u64 = 1_024;

        let budget = StorageBudget::new(StorageClass::Workspace, 8_192);
        let arena = ModelRowArena::new();
        let first_bytes = b"first".to_vec();
        let first_payload = first_bytes.capacity() as u64;
        let first = arena
            .intern_owned_leased(
                first_bytes,
                budget.reserve(CHARGE).expect("first row lease"),
            )
            .expect("first row");
        let first_offset = first.offset();
        let second_bytes = b"second".to_vec();
        let second_payload = second_bytes.capacity() as u64;
        let second = arena
            .intern_owned_leased(
                second_bytes,
                budget.reserve(CHARGE).expect("second row lease"),
            )
            .expect("second row");

        assert_eq!(budget.live(), CHARGE * 2);
        drop(first);
        assert_eq!(
            budget.live(),
            CHARGE * 2 - first_payload,
            "the freed slot keeps its metadata charge while the arena keeps capacity"
        );

        let replacement_bytes = b"replacement".to_vec();
        let replacement_payload = replacement_bytes.capacity() as u64;
        let replacement = arena
            .intern_owned_leased(
                replacement_bytes,
                budget.reserve(CHARGE).expect("replacement row lease"),
            )
            .expect("reused row slot");
        assert_eq!(replacement.offset(), first_offset);
        assert_eq!(
            budget.live(),
            CHARGE * 2 - first_payload + replacement_payload,
            "reusing a slot drops the replacement's duplicate metadata charge"
        );

        drop(second);
        assert_eq!(
            budget.live(),
            CHARGE * 2 - first_payload - second_payload + replacement_payload,
            "the other row's released slot metadata remains charged"
        );
        drop(replacement);
        assert_eq!(budget.live(), 0, "emptying the arena releases all metadata");
    }

    #[trace("FR-418-AC-15", "FR-101-AC-21")]
    #[test]
    fn reusing_a_row_slot_transfers_metadata_charge_to_the_new_storage_owner() {
        const CHARGE: u64 = 1_024;

        let first_budget = StorageBudget::new(StorageClass::Workspace, 4_096);
        let second_budget = StorageBudget::new(StorageClass::Workspace, 4_096);
        let arena = ModelRowArena::new();
        let first_bytes = b"first".to_vec();
        let first_payload = first_bytes.capacity() as u64;
        let first = arena
            .intern_owned_leased(
                first_bytes,
                first_budget.reserve(CHARGE).expect("first owner row lease"),
            )
            .expect("first owner row");
        let first_offset = first.offset();
        let other = arena
            .intern_owned_leased(
                b"other".to_vec(),
                second_budget
                    .reserve(CHARGE)
                    .expect("second owner row lease"),
            )
            .expect("second owner row");

        drop(first);
        assert_eq!(first_budget.live(), CHARGE - first_payload);
        let replacement = arena
            .intern_owned_leased(
                b"replacement".to_vec(),
                second_budget
                    .reserve(CHARGE)
                    .expect("replacement owner row lease"),
            )
            .expect("second owner reuses the stable slot");
        assert_eq!(replacement.offset(), first_offset);
        assert_eq!(
            first_budget.live(),
            0,
            "the prior owner releases metadata when another budget reuses its slot"
        );
        assert_eq!(second_budget.live(), CHARGE * 2);

        drop(other);
        drop(replacement);
        assert_eq!(second_budget.live(), 0);
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn row_callback_can_clone_its_live_handle() {
        let arena = ModelRowArena::new();
        let row = arena.intern(b"row").expect("row allocation");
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
