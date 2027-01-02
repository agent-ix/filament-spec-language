// SPDX-License-Identifier: AGPL-3.0-or-later
//! Owner-scoped exact model rows and product keys.

mod segments;

use std::collections::HashMap;
use std::hash::{Hash, Hasher};

use crate::row_view::{RowReadError, RowRef, RowSchema};
use ix_trace_rs::implements;

const ROW_SEGMENT_BYTES: usize = 64 * 1024;

/// A row handle meaningful only in the arena that allocated it.
///
/// The identity does not own or reference-count the row. The arena owner must
/// remain borrowed for every row read.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ModelRowId {
    owner: u64,
    index: u64,
}

impl ModelRowId {
    /// The stable offset within its owning arena.
    #[must_use]
    pub const fn offset(self) -> u64 {
        self.index
    }

    /// Opaque arena identity for in-process exact membership.
    pub const fn owner_id(self) -> u64 {
        self.owner
    }

    fn belongs_to(self, owner: u64) -> bool {
        self.owner == owner
    }
}

/// Exact row storage failures.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ModelRowError {
    /// A row, segment, or index allocation could not be reserved.
    Allocation,
    /// The arena exhausted its representable owner or row offsets.
    OffsetOverflow,
    /// A product key or row handle belongs to a different arena.
    WrongOwner,
    /// A row handle is not present in the named arena.
    UnknownRow,
    /// A row tile must contain at least one byte.
    EmptyTile,
    /// The supplied schema descriptor is invalid.
    InvalidSchema,
    /// A retained row has a byte length different from its schema.
    InvalidLength,
    /// A retained row contains non-zero canonical padding bits.
    NonCanonicalPadding,
    /// A field or product component belongs to another schema.
    WrongSchema,
    /// The checked row layout does not admit this value family.
    UnsupportedDomain,
    /// The caller's checked bounds stopped the row operation.
    Stopped,
    /// A selected field is absent from the checked schema.
    UnknownField,
    /// A selected object or target is absent from the checked schema.
    UnknownTarget,
    /// Two updates select the same semantic target.
    DuplicateTarget,
    /// A nested value selector is invalid for the checked value.
    InvalidPath,
}

/// Storage of canonical variable-size values. The segment owner checks each
/// location, including the complete range, before lending any bytes.
pub trait CanonicalSegments {
    /// Resolve only a location issued by this owner.
    #[implements("FR-1097-AC-7")]
    fn with_segment<R>(
        &self,
        location: crate::row_view::SegmentSlice,
        visit: impl FnOnce(&[u8]) -> R,
    ) -> Result<R, ModelRowError>;

    /// Intern a complete layout-issued payload and return its storage location.
    /// The layout retains semantic type identity in the containing row. A
    /// projected child cannot independently authorize publication.
    #[implements("FR-1097-AC-7")]
    fn intern_value(
        &mut self,
        value: crate::row_view::ValueRef<'_>,
    ) -> Result<crate::row_view::SegmentSlice, ModelRowError>;
}

impl From<RowReadError> for ModelRowError {
    fn from(error: RowReadError) -> Self {
        match error {
            RowReadError::InvalidSchema => Self::InvalidSchema,
            RowReadError::InvalidLength | RowReadError::OutOfBounds => Self::InvalidLength,
            RowReadError::NonCanonicalPadding => Self::NonCanonicalPadding,
            RowReadError::WrongSchema => Self::WrongSchema,
        }
    }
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

    /// Borrow one immutable row. The view cannot outlive this arena borrow.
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
#[derive(Clone, Debug)]
pub struct RowTiles<'a> {
    row: &'a [u8],
    tile_bytes: usize,
    next: usize,
}

impl<'a> RowTiles<'a> {
    /// Borrow an already-retained row as bounded contiguous byte tiles.
    pub fn new(row: &'a [u8], tile_bytes: usize) -> Result<Self, ModelRowError> {
        if tile_bytes == 0 {
            return Err(ModelRowError::EmptyTile);
        }
        Ok(Self {
            row,
            tile_bytes,
            next: 0,
        })
    }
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
struct RowRecord {
    admission: u64,
    issued: bool,
    schema: RowSchema,
    header: crate::row_view::SegmentSlice,
    payload_start: usize,
    payload_count: usize,
}

/// Append-only exact row storage with immutable published rows.
///
/// Rows share owner-held byte segments. Interning is exclusive, while reads
/// borrow directly from the owner and require no per-row lock or handle count.
#[derive(Debug)]
pub struct ModelRowArena {
    owner: u64,
    next_admission: u64,
    rows: Vec<RowRecord>,
    segments: Vec<Vec<u8>>,
    values: segments::ValueIndex,
    payloads: Vec<crate::row_view::PayloadEntry>,
    buckets: HashMap<u64, Vec<u64>>,
    hash: fn(&[u8]) -> u64,
}

struct StagedModelRow {
    record: RowRecord,
    hash: u64,
    new_bucket: Option<Vec<u64>>,
    checkpoint: segments::RowStorageCheckpoint,
}

/// An exact row identity reserved without allocating row storage.
#[must_use]
pub struct ModelRowSlot<'arena, 'row> {
    arena: &'arena mut ModelRowArena,
    row: RowRef<'row>,
    id: ModelRowId,
    admission: u64,
    vacant_hash: Option<u64>,
}

/// Owner-issued reservation identity. An aborted row's index can be reused,
/// but its admission number cannot be reassigned in this arena.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ModelRowAdmission {
    id: ModelRowId,
    admission: u64,
}

impl ModelRowAdmission {
    /// C1 identity to which this publication belongs.
    #[implements("FR-1097-AC-7")]
    pub fn id(self) -> ModelRowId {
        self.id
    }
}

/// A C1 admission query's exact, still-live source and owner-scoped identity.
/// Consume this inside the miss transaction before releasing the source loan.
#[must_use]
#[derive(Clone, Copy)]
pub struct ModelRowSourceWitness<'row> {
    row: RowRef<'row>,
    binding: ModelRowAdmission,
}

impl ModelRowSourceWitness<'_> {
    /// Identity selected by this exact C1 query.
    #[implements("FR-1097-AC-7")]
    pub fn id(&self) -> ModelRowId {
        self.binding.id
    }

    /// Keep the publication identity after checking the producer's source.
    #[implements("FR-1097-AC-7", "FR-1097-AC-8")]
    pub fn admission(&self) -> ModelRowAdmission {
        self.binding
    }

    /// Check that the producer lent the very source used by C1.
    #[implements("FR-1097-AC-7", "FR-1097-AC-9")]
    pub fn matches(&self, row: RowRef<'_>) -> bool {
        self.row.same_source(row)
    }
}

impl<'arena, 'row> ModelRowSlot<'arena, 'row> {
    /// Lend the checked query source before staging its reserved identity.
    #[implements("FR-1097-AC-7", "FR-1097-AC-8")]
    pub fn source_witness(&self) -> ModelRowSourceWitness<'row> {
        ModelRowSourceWitness {
            row: self.row,
            binding: ModelRowAdmission {
                id: self.id,
                admission: self.admission,
            },
        }
    }

    /// The exact row identity for the borrowed discovery query.
    pub fn id(&self) -> ModelRowId {
        self.id
    }

    /// Stage the borrowed row after admission, for commit or rollback.
    #[implements("FR-1097-AC-7", "FR-1097-AC-8", "FR-203-AC-14")]
    pub fn stage(self) -> Result<ModelRowReservation<'arena>, ModelRowError> {
        let Self {
            arena,
            row,
            id,
            admission,
            vacant_hash,
        } = self;
        let staged = if let Some(hash) = vacant_hash {
            arena
                .rows
                .try_reserve(1)
                .map_err(|_| ModelRowError::Allocation)?;
            arena
                .payloads
                .try_reserve(row.payload_count())
                .map_err(|_| ModelRowError::Allocation)?;
            arena
                .buckets
                .try_reserve(usize::from(!arena.buckets.contains_key(&hash)))
                .map_err(|_| ModelRowError::Allocation)?;
            let new_bucket = if let Some(indices) = arena.buckets.get_mut(&hash) {
                indices
                    .try_reserve(1)
                    .map_err(|_| ModelRowError::Allocation)?;
                None
            } else {
                let mut indices = Vec::new();
                indices
                    .try_reserve_exact(1)
                    .map_err(|_| ModelRowError::Allocation)?;
                Some(indices)
            };
            let checkpoint = arena.checkpoint_row_storage();
            let payload_start = arena.payloads.len();
            let header = match arena.append_contents(row) {
                Ok(header) => header,
                Err(error) => {
                    arena.rollback_row_storage(checkpoint);
                    return Err(error);
                }
            };
            Some(StagedModelRow {
                record: RowRecord {
                    admission,
                    issued: row.issued_by_layout(),
                    schema: row.schema(),
                    header,
                    payload_start,
                    payload_count: row.payload_count(),
                },
                hash,
                new_bucket,
                checkpoint,
            })
        } else {
            None
        };
        Ok(ModelRowReservation { arena, id, staged })
    }
}

/// Exclusive reservation for the C1 portion of one admitted discovery.
#[must_use]
pub struct ModelRowReservation<'a> {
    arena: &'a mut ModelRowArena,
    id: ModelRowId,
    staged: Option<StagedModelRow>,
}

impl ModelRowReservation<'_> {
    /// The exact arena-issued identity for the reserved C1 row.
    pub fn id(&self) -> ModelRowId {
        self.id
    }

    /// Publish the row after C2 has accepted the same identity.
    #[implements("FR-1097-AC-7", "FR-1097-AC-8", "FR-203-AC-14")]
    pub fn commit(mut self) -> ModelRowId {
        if let Some(staged) = self.staged.take() {
            self.arena.rows.push(staged.record);
            self.arena
                .buckets
                .entry(staged.hash)
                .or_insert_with(|| staged.new_bucket.expect("the index bucket was reserved"))
                .push(self.id.index);
        }
        self.id
    }
}

impl Drop for ModelRowReservation<'_> {
    fn drop(&mut self) {
        if let Some(staged) = self.staged.take() {
            self.arena.rollback_row_storage(staged.checkpoint);
        }
    }
}

impl Default for ModelRowArena {
    fn default() -> Self {
        Self::try_new().expect("model row arena owner id is available")
    }
}

impl ModelRowArena {
    /// Create an empty owner-scoped arena.
    #[must_use]
    #[implements("FR-101-AC-21")]
    pub fn new() -> Self {
        Self::default()
    }

    /// Stable owner identity used by scoped adapters to resolve segment loans.
    #[must_use]
    pub const fn owner_id(&self) -> u64 {
        self.owner
    }

    /// Create an empty owner-scoped arena without panicking on owner exhaustion.
    pub fn try_new() -> Result<Self, ModelRowError> {
        Self::try_with_hash(hash_row)
    }

    fn try_with_hash(hash: fn(&[u8]) -> u64) -> Result<Self, ModelRowError> {
        let owner = crate::row_view::try_next_owner().ok_or(ModelRowError::OffsetOverflow)?;
        Ok(Self {
            owner,
            next_admission: 0,
            rows: Vec::new(),
            segments: Vec::new(),
            values: segments::ValueIndex::default(),
            payloads: Vec::new(),
            buckets: HashMap::new(),
            hash,
        })
    }

    #[cfg(test)]
    fn with_hash(hash: fn(&[u8]) -> u64) -> Self {
        Self::try_with_hash(hash).expect("test arena owner id is available")
    }

    /// Intern a canonical borrowed row and return its compact owner-scoped ID.
    ///
    /// Hashes select candidates only. Schema identity and every row byte are
    /// compared before an existing ID is returned. New bytes are appended to
    /// an owner-held segment only after row, index, and segment capacity has
    /// been reserved.
    #[implements("FR-1097-AC-7")]
    pub fn intern(&mut self, row: RowRef<'_>) -> Result<ModelRowId, ModelRowError> {
        Ok(self.reserve_row(row)?.commit())
    }

    /// Stage an admitted row in this arena. Its future ID is available for
    /// the caller's atomic C2 publication; dropping the reservation releases
    /// unpublished row and payload storage.
    #[implements("FR-1097-AC-7", "FR-1097-AC-8", "FR-203-AC-14")]
    pub fn reserve_row(
        &mut self,
        row: RowRef<'_>,
    ) -> Result<ModelRowReservation<'_>, ModelRowError> {
        self.reserve_row_slot(row)?.stage()
    }

    /// Reserve the identity used by an admission query without copying bytes
    /// or allocating row or index capacity.
    #[implements("FR-1097-AC-7", "FR-1097-AC-8", "FR-203-AC-14")]
    pub fn reserve_row_slot<'arena, 'row>(
        &'arena mut self,
        row: RowRef<'row>,
    ) -> Result<ModelRowSlot<'arena, 'row>, ModelRowError> {
        row.check_publication()?;
        let schema = row.schema();
        let hash = self.row_hash(row);
        if let Some(index) = self.find_index(row, schema, hash) {
            let id = ModelRowId {
                owner: self.owner,
                index,
            };
            return Ok(ModelRowSlot {
                admission: self.publication_number(index)?,
                arena: self,
                row,
                id,
                vacant_hash: None,
            });
        }

        let index = u64::try_from(self.rows.len()).map_err(|_| ModelRowError::OffsetOverflow)?;
        let admission = self.next_admission;
        self.next_admission = admission
            .checked_add(1)
            .ok_or(ModelRowError::OffsetOverflow)?;
        let id = ModelRowId {
            owner: self.owner,
            index,
        };
        Ok(ModelRowSlot {
            arena: self,
            row,
            id,
            admission,
            vacant_hash: Some(hash),
        })
    }

    /// Find an equal row using this owner's existing schema-aware index.
    #[implements("FR-1097-AC-7")]
    pub fn find(&self, row: RowRef<'_>) -> Result<Option<ModelRowId>, ModelRowError> {
        row.check_publication()?;
        let index = self.find_index(row, row.schema(), self.row_hash(row));
        Ok(index.map(|index| ModelRowId {
            owner: self.owner,
            index,
        }))
    }

    /// Keep the original input loan on a physical hit for a new product position.
    #[implements("FR-1097-AC-7", "FR-1097-AC-8")]
    pub fn find_source<'row>(
        &self,
        row: RowRef<'row>,
    ) -> Result<Option<ModelRowSourceWitness<'row>>, ModelRowError> {
        let Some(id) = self.find(row)? else {
            return Ok(None);
        };
        Ok(Some(ModelRowSourceWitness {
            row,
            binding: ModelRowAdmission {
                id,
                admission: self.publication_number(id.index)?,
            },
        }))
    }

    #[implements("FR-1097-AC-7")]
    fn publication_number(&self, index: u64) -> Result<u64, ModelRowError> {
        let index = usize::try_from(index).map_err(|_| ModelRowError::UnknownRow)?;
        self.rows
            .get(index)
            .map(|record| record.admission)
            .ok_or(ModelRowError::UnknownRow)
    }

    /// Authenticate the published reservation even if a rollback reused its offset.
    #[implements("FR-1097-AC-7", "FR-1097-AC-8")]
    pub fn certifies(&self, binding: ModelRowAdmission) -> bool {
        binding.id.belongs_to(self.owner)
            && self.publication_number(binding.id.index) == Ok(binding.admission)
    }

    fn find_index(&self, row: RowRef<'_>, schema: RowSchema, hash: u64) -> Option<u64> {
        self.buckets.get(&hash).and_then(|indices| {
            indices.iter().copied().find(|index| {
                self.rows.get(*index as usize).is_some_and(|stored| {
                    stored.schema == schema && self.record_matches(stored, row)
                })
            })
        })
    }

    /// Borrow a canonical row from this arena.
    #[implements("FR-1097-AC-7")]
    pub fn row(&self, id: ModelRowId) -> Result<RowRef<'_>, ModelRowError> {
        if !id.belongs_to(self.owner) {
            return Err(ModelRowError::WrongOwner);
        }
        let record = self
            .rows
            .get(usize::try_from(id.index).map_err(|_| ModelRowError::UnknownRow)?)
            .ok_or(ModelRowError::UnknownRow)?;
        let bytes = record.header.resolve(self.owner, &self.segments)?;
        let payload_end = record
            .payload_start
            .checked_add(record.payload_count)
            .ok_or(ModelRowError::UnknownRow)?;
        let payloads = self
            .payloads
            .get(record.payload_start..payload_end)
            .ok_or(ModelRowError::UnknownRow)?;
        RowRef::try_from_parts(
            bytes,
            record.schema,
            self.owner,
            &self.segments,
            payloads,
            record.issued,
        )
        .map_err(Into::into)
    }

    /// Test exact membership without allocating an ID.
    #[implements("FR-1097-AC-7")]
    pub fn contains(&self, row: RowRef<'_>) -> bool {
        let schema = row.schema();
        let hash = self.row_hash(row);
        self.buckets.get(&hash).is_some_and(|indices| {
            indices.iter().any(|index| {
                self.rows.get(*index as usize).is_some_and(|stored| {
                    stored.schema == schema && self.record_matches(stored, row)
                })
            })
        })
    }

    /// Borrow an exact row through an owner-checked ID for a callback.
    #[implements("FR-1097-AC-7")]
    pub fn with_row<R>(
        &self,
        id: &ModelRowId,
        use_row: impl FnOnce(&[u8]) -> R,
    ) -> Result<R, ModelRowError> {
        self.row(*id).map(|row| use_row(row.bytes()))
    }

    /// Borrow a row as bounded contiguous tiles without copying its bytes.
    #[implements("FR-1097-AC-7")]
    pub fn with_row_tiles<R>(
        &self,
        id: &ModelRowId,
        tile_bytes: usize,
        use_tiles: impl FnOnce(RowTiles<'_>) -> R,
    ) -> Result<R, ModelRowError> {
        if tile_bytes == 0 {
            return Err(ModelRowError::EmptyTile);
        }
        self.row(*id).map(|row| {
            use_tiles(RowTiles {
                row: row.bytes(),
                tile_bytes,
                next: 0,
            })
        })
    }

    /// Compare row identity across owners by complete schema and row contents.
    #[implements("FR-1097-AC-7")]
    pub fn structurally_eq(
        &self,
        left: &ModelRowId,
        other: &Self,
        right: &ModelRowId,
    ) -> Result<bool, ModelRowError> {
        let left = self.row(*left)?;
        let right = other.row(*right)?;
        Ok(rows_equal(left, right))
    }

    /// Retained segment and index capacity bytes, read outside row operations.
    #[must_use]
    pub fn retained_capacity_bytes(&self) -> usize {
        self.segments
            .iter()
            .fold(0usize, |total, segment| {
                total.saturating_add(segment.capacity())
            })
            .saturating_add(self.values.capacity_bytes())
            .saturating_add(
                self.rows
                    .capacity()
                    .saturating_mul(std::mem::size_of::<RowRecord>()),
            )
            .saturating_add(
                self.buckets
                    .capacity()
                    .saturating_mul(std::mem::size_of::<(u64, Vec<u64>)>()),
            )
            .saturating_add(self.buckets.values().fold(0usize, |total, indices| {
                total.saturating_add(
                    indices
                        .capacity()
                        .saturating_mul(std::mem::size_of::<u64>()),
                )
            }))
            .saturating_add(self.payloads.iter().fold(0usize, |n, entry| {
                n.saturating_add(entry.clock_capacity_bytes())
            }))
            .saturating_add(
                self.payloads
                    .capacity()
                    .saturating_mul(std::mem::size_of::<crate::row_view::PayloadEntry>()),
            )
    }

    fn row_hash(&self, row: RowRef<'_>) -> u64 {
        let mut hash = (self.hash)(row.bytes());
        // Variable rows often have identical inline directories. Include their
        // ordered contents so they do not all land in a single collision chain.
        for ordinal in 0..row.payload_count() {
            if let Ok(bytes) = row.payload_at(ordinal) {
                hash = hash.rotate_left(13) ^ (self.hash)(bytes);
            }
        }
        hash
    }

    fn record_matches(&self, record: &RowRecord, row: RowRef<'_>) -> bool {
        if record.header.resolve(self.owner, &self.segments) != Ok(row.bytes())
            || record.payload_count != row.payload_count()
        {
            return false;
        }
        let Some(end) = record.payload_start.checked_add(record.payload_count) else {
            return false;
        };
        let Some(payloads) = self.payloads.get(record.payload_start..end) else {
            return false;
        };
        payloads.iter().enumerate().all(|(ordinal, stored)| {
            stored
                .location
                .resolve(self.owner, &self.segments)
                .is_ok_and(|bytes| row.payload_at(ordinal) == Ok(bytes))
        })
    }

    fn owns(&self, id: ModelRowId) -> bool {
        id.belongs_to(self.owner) && usize::try_from(id.index).is_ok_and(|i| i < self.rows.len())
    }
}

/// An ordered product of model rows under one owning arena.
#[derive(Debug)]
pub struct ProductKey {
    schema: Vec<u8>,
    rows: Vec<ModelRowId>,
}

impl ProductKey {
    /// Build an ordered product key from rows owned by `arena`.
    #[implements("FR-1097-AC-7")]
    pub fn new<R: SchemaRows>(arena: &R, rows: Vec<ModelRowId>) -> Result<Self, ModelRowError> {
        Self::new_scoped(arena, rows, Vec::new())
    }

    /// Build an ordered product key with an exact checked-layout identity.
    #[implements("FR-1097-AC-7")]
    pub fn new_scoped<R: SchemaRows>(
        arena: &R,
        rows: Vec<ModelRowId>,
        schema: Vec<u8>,
    ) -> Result<Self, ModelRowError> {
        for row in &rows {
            let row_schema = arena.with_row_view(row, |view| view.schema())?;
            if row_schema != arena.schema() {
                return Err(ModelRowError::WrongSchema);
            }
        }
        Ok(Self { schema, rows })
    }

    /// The ordered row IDs in this product key.
    #[must_use]
    #[implements("FR-1097-AC-7")]
    pub fn rows(&self) -> &[ModelRowId] {
        &self.rows
    }

    /// Compare product keys across owners by exact component rows.
    #[implements("FR-1097-AC-7")]
    pub fn structurally_eq<R: SchemaRows>(
        &self,
        left_arena: &R,
        other: &Self,
        right_arena: &R,
    ) -> Result<bool, ModelRowError> {
        if self.schema != other.schema || self.rows.len() != other.rows.len() {
            return Ok(false);
        }
        for (left, right) in self.rows.iter().zip(&other.rows) {
            if !left_arena.equivalent(left, right_arena, right)? {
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

fn rows_equal(left: RowRef<'_>, right: RowRef<'_>) -> bool {
    left.schema() == right.schema()
        && left.bytes() == right.bytes()
        && left.payload_count() == right.payload_count()
        && (0..left.payload_count())
            .all(|ordinal| left.payload_at(ordinal).ok() == right.payload_at(ordinal).ok())
}

#[cfg(test)]
mod tests {
    use super::{
        ModelRowArena, ModelRowError, ModelRowId, ProductKey, RowReadError, RowRef, RowSchema,
        SchemaRows,
    };
    fn schema(byte_len: usize, bit_len: usize) -> RowSchema {
        RowSchema::try_new(byte_len, bit_len).expect("checked test row shape")
    }
    use ix_trace_rs::trace;

    struct InlineRows(ModelRowArena, RowSchema);

    impl SchemaRows for InlineRows {
        fn schema(&self) -> RowSchema {
            self.1
        }

        fn intern_row(&mut self, row: RowRef<'_>) -> Result<ModelRowId, ModelRowError> {
            if row.schema() != self.schema() {
                return Err(ModelRowError::WrongSchema);
            }
            self.0.intern(row)
        }

        fn with_row_view<R>(
            &self,
            id: &ModelRowId,
            visit: impl FnOnce(RowRef<'_>) -> R,
        ) -> Result<R, ModelRowError> {
            self.0.row(*id).map(visit)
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

    fn checked_row(bytes: &[u8], schema: RowSchema) -> RowRef<'_> {
        RowRef::try_from_bytes(bytes, schema).expect("test row is canonical")
    }

    #[test]
    #[trace("FR-1097-AC-7", "FR-1097-AC-8", "FR-1097-AC-9")]
    fn source_witness_distinguishes_equal_loans_on_both_misses_and_hits() {
        let schema = schema(1, 1);
        let first_bytes = [1_u8];
        let second_bytes = [1_u8];
        let first = checked_row(&first_bytes, schema);
        let second = checked_row(&second_bytes, schema);
        let mut arena = ModelRowArena::new();
        let slot = arena.reserve_row_slot(first).unwrap();
        let witness = slot.source_witness();
        assert!(witness.matches(first));
        assert!(!witness.matches(second));
        let id = slot.stage().unwrap().commit();
        assert_eq!(witness.id(), id);
        let hit = arena.find_source(second).unwrap().unwrap();
        assert_eq!(hit.id(), id);
        assert!(hit.matches(second));
        assert!(!hit.matches(first));
        assert!(arena
            .find_source(checked_row(&[0], schema))
            .unwrap()
            .is_none());
    }

    #[test]
    #[trace("FR-1097-AC-7", "FR-1097-AC-8", "FR-203-AC-14")]
    fn prospective_row_slot_copies_nothing_and_staged_row_rolls_back() {
        use crate::row_view::{PayloadIssuer, RowBuffer};

        let (schema, issuer) = PayloadIssuer::try_new(1, 8).unwrap();
        let mut buffer = RowBuffer::new();
        buffer.try_extend_from_slice(&[1]).unwrap();
        buffer.try_push_payload(b"payload").unwrap();
        issuer.finish(&mut buffer).unwrap();
        let row = buffer.try_row(schema).unwrap();
        let mut arena = ModelRowArena::new();

        let slot = arena.reserve_row_slot(row).unwrap();
        let id = slot.id();
        assert!(slot.arena.segments.is_empty());
        assert_eq!(slot.arena.rows.capacity(), 0);
        assert_eq!(slot.arena.payloads.capacity(), 0);
        assert_eq!(slot.arena.buckets.capacity(), 0);
        let reservation = slot.stage().unwrap();
        assert!(!reservation.arena.segments.is_empty());
        assert_eq!(reservation.arena.payloads.len(), 1);
        assert!(matches!(
            reservation.arena.row(id),
            Err(ModelRowError::UnknownRow)
        ));
        drop(reservation);
        assert!(arena.segments.is_empty());
        assert!(arena.payloads.is_empty());
        assert!(matches!(arena.row(id), Err(ModelRowError::UnknownRow)));

        let slot = arena.reserve_row_slot(row).unwrap();
        assert_eq!(slot.id(), id);
        assert_eq!(slot.stage().unwrap().commit(), id);
        assert_eq!(arena.row(id).unwrap().bytes(), &[1]);
        assert_eq!(arena.row(id).unwrap().payload_at(0).unwrap(), b"payload");
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn schema_rows_validate_each_owner_before_borrowing() {
        let owned_schema = schema(1, 1);
        let mut left = InlineRows(ModelRowArena::new(), owned_schema);
        let mut right = InlineRows(ModelRowArena::new(), owned_schema);
        let row = checked_row(&[1], owned_schema);
        let a = left.intern_row(row).unwrap();
        let b = right.intern_row(row).unwrap();
        assert!(left.equivalent(&a, &right, &b).unwrap());
        assert_eq!(
            left.with_row_view(&b, |_| ()),
            Err(ModelRowError::WrongOwner)
        );
        let foreign_schema = schema(1, 1);
        let alien = checked_row(&[1], foreign_schema);
        assert_eq!(left.intern_row(alien), Err(ModelRowError::WrongSchema));
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn collision_checks_schema_and_full_row_bytes_across_owners() {
        let other_schema = schema(2, 16);
        let schema = schema(2, 16);
        let left = ModelRowArena::with_hash(|_| 0);
        let right = ModelRowArena::with_hash(|_| 0);
        let mut left = left;
        let mut right = right;
        let left_prefix = left.intern(checked_row(&[0x10, 0x20], schema)).unwrap();
        let left_row = left.intern(checked_row(&[0x30, 0x40], schema)).unwrap();
        let right_row = right.intern(checked_row(&[0x30, 0x40], schema)).unwrap();
        let right_unequal = right.intern(checked_row(&[0x30, 0x41], schema)).unwrap();
        let right_other_schema = right
            .intern(checked_row(&[0x30, 0x40], other_schema))
            .unwrap();

        assert_ne!(left_prefix, left_row);
        assert!(left.structurally_eq(&left_row, &right, &right_row).unwrap());
        assert!(!left
            .structurally_eq(&left_row, &right, &right_unequal)
            .unwrap());
        assert!(!left
            .structurally_eq(&left_row, &right, &right_other_schema)
            .unwrap());
        assert_eq!(left.row(right_row), Err(ModelRowError::WrongOwner));
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn rows_are_borrowed_from_stable_owner_segments() {
        let schema = schema(3, 24);
        let mut arena = ModelRowArena::new();
        let first = arena.intern(checked_row(b"one", schema)).unwrap();
        let second = arena.intern(checked_row(b"two", schema)).unwrap();
        let borrowed = arena.row(first).unwrap();
        assert_eq!(borrowed.bytes(), b"one");
        assert_eq!(borrowed.schema(), schema);
        assert_eq!(arena.row(second).unwrap().bytes(), b"two");
        assert_eq!(arena.row(first).unwrap().bytes(), b"one");
        assert!(arena.retained_capacity_bytes() >= b"one".len() + b"two".len());
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn payload_content_not_owner_local_segment_identity_defines_rows() {
        use crate::row_view::{PayloadIssuer, RowBuffer};

        let (schema, issuer) = PayloadIssuer::try_new(1, 8).unwrap();
        let mut left_buffer = RowBuffer::new();
        let mut right_buffer = RowBuffer::new();
        left_buffer.try_extend_from_slice(&[0]).unwrap();
        right_buffer.try_extend_from_slice(&[0]).unwrap();
        let left_location = left_buffer.try_push_payload(b"same").unwrap();
        let right_location = right_buffer.try_push_payload(b"same").unwrap();
        assert_ne!(
            left_location.segment.owner(),
            right_location.segment.owner()
        );

        let mut left = ModelRowArena::new();
        let mut right = ModelRowArena::new();
        issuer.finish(&mut left_buffer).unwrap();
        issuer.finish(&mut right_buffer).unwrap();
        let left_id = left.intern(left_buffer.try_row(schema).unwrap()).unwrap();
        let right_id = right.intern(right_buffer.try_row(schema).unwrap()).unwrap();
        assert!(left.structurally_eq(&left_id, &right, &right_id).unwrap());
        assert_eq!(left.row(left_id).unwrap().payload_at(0).unwrap(), b"same");
        assert_eq!(right.row(right_id).unwrap().payload_at(0).unwrap(), b"same");
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn payload_collision_confirmation_checks_ordered_contents() {
        use crate::row_view::{PayloadIssuer, RowBuffer};

        let (schema, issuer) = PayloadIssuer::try_new(1, 8).unwrap();
        let mut first = RowBuffer::new();
        first.try_extend_from_slice(&[0]).unwrap();
        first.try_push_payload(b"left").unwrap();
        let mut second = RowBuffer::new();
        second.try_extend_from_slice(&[0]).unwrap();
        second.try_push_payload(b"right").unwrap();
        issuer.finish(&mut first).unwrap();
        issuer.finish(&mut second).unwrap();
        let mut arena = ModelRowArena::with_hash(|_| 0);
        let left = arena.intern(first.try_row(schema).unwrap()).unwrap();
        let right = arena.intern(second.try_row(schema).unwrap()).unwrap();
        assert_ne!(left, right);
        assert!(!arena.structurally_eq(&left, &arena, &right).unwrap());
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn retained_payload_locator_is_scoped_to_its_row() {
        use crate::row_view::{PayloadIssuer, RowBuffer};

        let (schema, issuer) = PayloadIssuer::try_new(1, 8).unwrap();
        let mut first = RowBuffer::new();
        first.try_extend_from_slice(&[0]).unwrap();
        first.try_push_payload(b"first").unwrap();
        let mut second = RowBuffer::new();
        second.try_extend_from_slice(&[0]).unwrap();
        second.try_push_payload(b"second").unwrap();
        let mut arena = ModelRowArena::new();
        issuer.finish(&mut first).unwrap();
        issuer.finish(&mut second).unwrap();
        let first_id = arena.intern(first.try_row(schema).unwrap()).unwrap();
        let second_id = arena.intern(second.try_row(schema).unwrap()).unwrap();

        let first_row = arena.row(first_id).unwrap();
        let second_row = arena.row(second_id).unwrap();
        let first_locator = first_row.payload_locator(0).unwrap();
        let second_locator = second_row.payload_locator(0).unwrap();
        assert_eq!(first_row.payload(first_locator).unwrap(), b"first");
        assert_eq!(second_row.payload(second_locator).unwrap(), b"second");
        assert_eq!(
            first_row.payload(second_locator),
            Err(RowReadError::InvalidSchema)
        );
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn owner_tokens_reject_foreign_and_stale_ids() {
        let schema = schema(1, 8);
        let old_id = {
            let mut arena = ModelRowArena::new();
            arena.intern(checked_row(b"x", schema)).unwrap()
        };
        let mut current = ModelRowArena::new();
        let current_id = current.intern(checked_row(b"x", schema)).unwrap();
        assert_ne!(old_id, current_id);
        assert_eq!(current.row(old_id), Err(ModelRowError::WrongOwner));
        assert_eq!(
            current.row(ModelRowId {
                owner: current.owner,
                index: 99
            }),
            Err(ModelRowError::UnknownRow)
        );
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn row_tiles_preserve_order_without_copying() {
        let schema = schema(10, 80);
        let mut arena = ModelRowArena::new();
        let id = arena.intern(checked_row(b"abcdefghij", schema)).unwrap();
        let tiles = arena
            .with_row_tiles(&id, 4, |tiles| {
                assert_eq!(tiles.len(), 3);
                tiles.map(<[u8]>::to_vec).collect::<Vec<_>>()
            })
            .unwrap();
        assert_eq!(tiles, [b"abcd".to_vec(), b"efgh".to_vec(), b"ij".to_vec()]);
        assert_eq!(
            arena.with_row_tiles(&id, 0, |_| ()),
            Err(ModelRowError::EmptyTile)
        );
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn product_keys_preserve_order_and_compare_rows_across_owners() {
        let schema = schema(1, 8);
        let mut left = InlineRows(ModelRowArena::new(), schema);
        let mut right = InlineRows(ModelRowArena::new(), schema);
        let left_a = left.intern_row(checked_row(b"a", schema)).unwrap();
        let left_b = left.intern_row(checked_row(b"b", schema)).unwrap();
        let right_a = right.intern_row(checked_row(b"a", schema)).unwrap();
        let right_b = right.intern_row(checked_row(b"b", schema)).unwrap();
        let left_key = ProductKey::new(&left, vec![left_a, left_b]).unwrap();
        let right_key = ProductKey::new(&right, vec![right_a, right_b]).unwrap();
        let reversed = ProductKey::new(&right, vec![right_b, right_a]).unwrap();
        assert!(left_key.structurally_eq(&left, &right_key, &right).unwrap());
        assert!(!left_key.structurally_eq(&left, &reversed, &right).unwrap());
        assert!(matches!(
            ProductKey::new(&right, vec![left_a]),
            Err(ModelRowError::WrongOwner)
        ));
    }
}
