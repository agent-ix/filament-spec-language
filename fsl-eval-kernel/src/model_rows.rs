// SPDX-License-Identifier: AGPL-3.0-or-later
//! Owner-scoped exact model rows and product keys.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, Mutex};

use filament_exact::StorageLease;
use ix_trace_rs::implements;

#[derive(Debug)]
struct OwnerTag;

/// A row handle meaningful only in the arena that allocated it.
#[derive(Clone, Debug)]
pub struct ModelRowId {
    owner: Arc<OwnerTag>,
    index: u64,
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
    /// The supplied lease is smaller than the owned row.
    InsufficientLease,
    /// A product key contains a row from a different owner.
    WrongOwner,
    /// A row handle is not live in the named arena.
    UnknownRow,
}

#[derive(Debug)]
struct ArenaData {
    rows: Vec<Arc<[u8]>>,
    leases: Vec<StorageLease>,
    buckets: HashMap<u64, Vec<u64>>,
    hash: fn(&[u8]) -> u64,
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
        Self::with_hash(hash_row)
    }
}

impl ModelRowArena {
    /// Create an empty owner-scoped arena.
    #[must_use]
    #[implements("FR-101-AC-21")]
    pub fn new() -> Self {
        Self::default()
    }

    fn with_hash(hash: fn(&[u8]) -> u64) -> Self {
        Self {
            owner: Arc::new(OwnerTag),
            data: Arc::new(Mutex::new(ArenaData {
                rows: Vec::new(),
                leases: Vec::new(),
                buckets: HashMap::new(),
                hash,
            })),
        }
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

    /// Intern an owned complete row without copying its bytes.
    #[implements("FR-101-AC-21")]
    pub fn intern_owned(&self, bytes: Vec<u8>) -> Result<ModelRowId, ModelRowError> {
        self.intern_owned_with_lease(bytes, None)
    }

    /// Intern an owned row and retain the storage lease for its arena lifetime.
    ///
    /// The lease must cover all row bytes. If the row already exists, the
    /// unused lease is dropped and the existing row remains the sole owner.
    #[implements("FR-101-AC-21")]
    pub fn intern_owned_leased(
        &self,
        bytes: Vec<u8>,
        lease: StorageLease,
    ) -> Result<ModelRowId, ModelRowError> {
        if u64::try_from(bytes.len()).map_or(true, |size| size > lease.bytes()) {
            return Err(ModelRowError::InsufficientLease);
        }
        self.intern_owned_with_lease(bytes, Some(lease))
    }

    fn intern_owned_with_lease(
        &self,
        bytes: Vec<u8>,
        lease: Option<StorageLease>,
    ) -> Result<ModelRowId, ModelRowError> {
        let mut data = self
            .data
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        let hash = (data.hash)(&bytes);
        if let Some(indices) = data.buckets.get(&hash) {
            for index in indices {
                if data.rows[*index as usize].as_ref() == bytes.as_slice() {
                    return Ok(ModelRowId {
                        owner: Arc::clone(&self.owner),
                        index: *index,
                    });
                }
            }
        }
        let index = u64::try_from(data.rows.len()).map_err(|_| ModelRowError::OffsetOverflow)?;
        data.rows
            .try_reserve(1)
            .map_err(|_| ModelRowError::Allocation)?;
        if lease.is_some() {
            data.leases
                .try_reserve(1)
                .map_err(|_| ModelRowError::Allocation)?;
        }
        match data.buckets.get_mut(&hash) {
            Some(bucket) => bucket
                .try_reserve(1)
                .map_err(|_| ModelRowError::Allocation)?,
            None => data
                .buckets
                .try_reserve(1)
                .map_err(|_| ModelRowError::Allocation)?,
        }
        data.rows.push(Arc::from(bytes));
        if let Some(lease) = lease {
            data.leases.push(lease);
        }
        let bucket = data.buckets.entry(hash).or_default();
        bucket.push(index);
        Ok(ModelRowId {
            owner: Arc::clone(&self.owner),
            index,
        })
    }

    /// Borrow an exact row through an owner-checked ID.
    #[implements("FR-101-AC-21")]
    pub fn get(&self, id: &ModelRowId) -> Result<Arc<[u8]>, ModelRowError> {
        if !id.belongs_to(&self.owner) {
            return Err(ModelRowError::WrongOwner);
        }
        let data = self
            .data
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        data.rows
            .get(usize::try_from(id.index).map_err(|_| ModelRowError::UnknownRow)?)
            .cloned()
            .ok_or(ModelRowError::UnknownRow)
    }

    /// Compare row identity across owners by complete structural bytes.
    #[implements("FR-101-AC-21")]
    pub fn structurally_eq(
        &self,
        left: &ModelRowId,
        other: &Self,
        right: &ModelRowId,
    ) -> Result<bool, ModelRowError> {
        Ok(self.get(left)?.as_ref() == other.get(right)?.as_ref())
    }

    fn owns(&self, id: &ModelRowId) -> bool {
        id.belongs_to(&self.owner)
    }
}

/// An ordered product of model rows under one owning arena.
#[derive(Clone, Debug)]
pub struct ProductKey {
    owner: Arc<OwnerTag>,
    rows: Arc<[ModelRowId]>,
}

impl ProductKey {
    /// Build an ordered product key from rows owned by `arena`.
    #[implements("FR-101-AC-22")]
    pub fn new(arena: &ModelRowArena, rows: Vec<ModelRowId>) -> Result<Self, ModelRowError> {
        if rows.iter().any(|row| !arena.owns(row)) {
            return Err(ModelRowError::WrongOwner);
        }
        Ok(Self {
            owner: Arc::clone(&arena.owner),
            rows: Arc::from(rows),
        })
    }

    /// The ordered row handles in this product key.
    #[must_use]
    #[implements("FR-101-AC-22")]
    pub fn rows(&self) -> &[ModelRowId] {
        &self.rows
    }

    /// Compare product keys across owners by exact component rows.
    #[implements("FR-101-AC-22")]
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
        assert_ne!(left_a, right_a);
        assert_ne!(left_a, left_b);
        assert!(left
            .structurally_eq(&left_a, &right, &right_a)
            .expect("cross-owner structural compare"));
        assert!(!left
            .structurally_eq(&left_b, &right, &right_a)
            .expect("different exact bytes stay distinct"));
        assert_eq!(right.get(&left_a), Err(ModelRowError::WrongOwner));
    }

    #[trace("FR-101-AC-22")]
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

    #[trace("FR-101-AC-21")]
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
        assert_eq!(budget.live(), 0, "dropping the arena releases its row");
    }
}
