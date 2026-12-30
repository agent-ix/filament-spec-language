// SPDX-License-Identifier: AGPL-3.0-or-later
//! Owner-scoped exact model rows and product keys.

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

    /// Intern the exact semantic value and issue an owner-scoped location.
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
    schema: RowSchema,
    segment: usize,
    offset: usize,
    length: usize,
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
    rows: Vec<RowRecord>,
    segments: Vec<Vec<u8>>,
    payloads: Vec<crate::row_view::SegmentSlice>,
    buckets: HashMap<u64, Vec<u64>>,
    hash: fn(&[u8]) -> u64,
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

    /// Create an empty owner-scoped arena without panicking on owner exhaustion.
    pub fn try_new() -> Result<Self, ModelRowError> {
        Self::try_with_hash(hash_row)
    }

    fn try_with_hash(hash: fn(&[u8]) -> u64) -> Result<Self, ModelRowError> {
        let owner = crate::row_view::try_next_owner().ok_or(ModelRowError::OffsetOverflow)?;
        Ok(Self {
            owner,
            rows: Vec::new(),
            segments: Vec::new(),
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
        let bytes = row.bytes();
        let schema = row.schema();
        let hash = (self.hash)(bytes);
        if let Some(index) = self.buckets.get(&hash).and_then(|indices| {
            indices.iter().copied().find(|index| {
                self.rows.get(*index as usize).is_some_and(|stored| {
                    stored.schema == schema && self.record_matches(stored, row)
                })
            })
        }) {
            return Ok(ModelRowId {
                owner: self.owner,
                index,
            });
        }

        let index = u64::try_from(self.rows.len()).map_err(|_| ModelRowError::OffsetOverflow)?;
        let mut payload_bytes = 0usize;
        for ordinal in 0..row.payload_count() {
            payload_bytes = payload_bytes
                .checked_add(row.payload_at(ordinal)?.len())
                .ok_or(ModelRowError::OffsetOverflow)?;
        }
        let appended_bytes = bytes
            .len()
            .checked_add(payload_bytes)
            .ok_or(ModelRowError::OffsetOverflow)?;
        let mut staged = Vec::new();
        staged
            .try_reserve_exact(appended_bytes)
            .map_err(|_| ModelRowError::Allocation)?;
        staged.extend_from_slice(bytes);
        for ordinal in 0..row.payload_count() {
            staged.extend_from_slice(row.payload_at(ordinal)?);
        }
        let needs_segment = self.segments.last().is_none_or(|segment| {
            segment.capacity().saturating_sub(segment.len()) < appended_bytes
        });
        let segment_index = if needs_segment {
            self.segments.len()
        } else {
            self.segments.len().saturating_sub(1)
        };
        let segment_offset = if needs_segment {
            0
        } else {
            self.segments.last().map_or(0, Vec::len)
        };
        let payload_start = self.payloads.len();
        let mut pending_locations = Vec::new();
        pending_locations
            .try_reserve_exact(row.payload_count())
            .map_err(|_| ModelRowError::Allocation)?;
        let segment_id = crate::row_view::SegmentId::new(
            self.owner,
            u64::try_from(segment_index).map_err(|_| ModelRowError::OffsetOverflow)?,
        );
        let mut next_offset = segment_offset
            .checked_add(bytes.len())
            .ok_or(ModelRowError::OffsetOverflow)?;
        for ordinal in 0..row.payload_count() {
            let value = row.payload_at(ordinal)?;
            pending_locations.push(crate::row_view::SegmentSlice {
                segment: segment_id,
                offset: u64::try_from(next_offset).map_err(|_| ModelRowError::OffsetOverflow)?,
                length: u64::try_from(value.len()).map_err(|_| ModelRowError::OffsetOverflow)?,
            });
            next_offset = next_offset
                .checked_add(value.len())
                .ok_or(ModelRowError::OffsetOverflow)?;
        }

        let mut new_segment = if needs_segment {
            let mut segment = Vec::new();
            segment
                .try_reserve_exact(appended_bytes.max(ROW_SEGMENT_BYTES))
                .map_err(|_| ModelRowError::Allocation)?;
            Some(segment)
        } else {
            None
        };
        self.rows
            .try_reserve(1)
            .map_err(|_| ModelRowError::Allocation)?;
        self.payloads
            .try_reserve(row.payload_count())
            .map_err(|_| ModelRowError::Allocation)?;
        self.buckets
            .try_reserve(usize::from(!self.buckets.contains_key(&hash)))
            .map_err(|_| ModelRowError::Allocation)?;
        let mut new_bucket = if let Some(indices) = self.buckets.get_mut(&hash) {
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
        if needs_segment {
            self.segments
                .try_reserve(1)
                .map_err(|_| ModelRowError::Allocation)?;
        } else {
            self.segments
                .last_mut()
                .ok_or(ModelRowError::UnknownRow)?
                .try_reserve(appended_bytes)
                .map_err(|_| ModelRowError::Allocation)?;
        }

        let target = if let Some(segment) = new_segment.as_mut() {
            segment
        } else {
            self.segments.last_mut().ok_or(ModelRowError::UnknownRow)?
        };
        target.extend_from_slice(&staged);
        if let Some(segment) = new_segment.take() {
            self.segments.push(segment);
        }
        self.payloads.extend_from_slice(&pending_locations);
        self.rows.push(RowRecord {
            schema,
            segment: segment_index,
            offset: segment_offset,
            length: bytes.len(),
            payload_start,
            payload_count: row.payload_count(),
        });
        self.buckets
            .entry(hash)
            .or_insert_with(|| new_bucket.take().unwrap_or_default())
            .push(index);
        Ok(ModelRowId {
            owner: self.owner,
            index,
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
        let bytes = self.row_bytes(record);
        let payload_end = record
            .payload_start
            .checked_add(record.payload_count)
            .ok_or(ModelRowError::UnknownRow)?;
        let payloads = self
            .payloads
            .get(record.payload_start..payload_end)
            .ok_or(ModelRowError::UnknownRow)?;
        RowRef::try_from_parts(bytes, record.schema, self.owner, &self.segments, payloads)
            .map_err(Into::into)
    }

    /// Test exact membership without allocating an ID.
    #[implements("FR-1097-AC-7")]
    pub fn contains(&self, row: RowRef<'_>) -> bool {
        let bytes = row.bytes();
        let schema = row.schema();
        let hash = (self.hash)(bytes);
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
            .saturating_add(
                self.payloads
                    .capacity()
                    .saturating_mul(std::mem::size_of::<crate::row_view::SegmentSlice>()),
            )
    }

    fn row_bytes(&self, record: &RowRecord) -> &[u8] {
        let Some(segment) = self.segments.get(record.segment) else {
            return &[];
        };
        let Some(end) = record.offset.checked_add(record.length) else {
            return &[];
        };
        segment.get(record.offset..end).unwrap_or_default()
    }

    fn record_matches(&self, record: &RowRecord, row: RowRef<'_>) -> bool {
        if self.row_bytes(record) != row.bytes() || record.payload_count != row.payload_count() {
            return false;
        }
        let Some(end) = record.payload_start.checked_add(record.payload_count) else {
            return false;
        };
        let Some(payloads) = self.payloads.get(record.payload_start..end) else {
            return false;
        };
        payloads.iter().enumerate().all(|(ordinal, stored)| {
            let Some(segment_index) = usize::try_from(stored.segment.index()).ok() else {
                return false;
            };
            let Some(segment) = self.segments.get(segment_index) else {
                return false;
            };
            let Some(start) = usize::try_from(stored.offset).ok() else {
                return false;
            };
            let Some(length) = usize::try_from(stored.length).ok() else {
                return false;
            };
            let Some(end) = start.checked_add(length) else {
                return false;
            };
            segment.get(start..end) == row.payload_at(ordinal).ok()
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
            let row_schema = arena.with_row_view(row, RowRef::schema)?;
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
        let schema = schema(2, 16);
        let other_schema = schema(2, 16);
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
        use crate::row_view::RowBuffer;

        let schema = schema(1, 8);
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
        let left_id = left.intern(left_buffer.try_row(schema).unwrap()).unwrap();
        let right_id = right.intern(right_buffer.try_row(schema).unwrap()).unwrap();
        assert!(left.structurally_eq(&left_id, &right, &right_id).unwrap());
        assert_eq!(left.row(left_id).unwrap().payload_at(0).unwrap(), b"same");
        assert_eq!(right.row(right_id).unwrap().payload_at(0).unwrap(), b"same");
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn payload_collision_confirmation_checks_ordered_contents() {
        use crate::row_view::RowBuffer;

        let schema = schema(1, 8);
        let mut first = RowBuffer::new();
        first.try_extend_from_slice(&[0]).unwrap();
        first.try_push_payload(b"left").unwrap();
        let mut second = RowBuffer::new();
        second.try_extend_from_slice(&[0]).unwrap();
        second.try_push_payload(b"right").unwrap();
        let mut arena = ModelRowArena::with_hash(|_| 0);
        let left = arena.intern(first.try_row(schema).unwrap()).unwrap();
        let right = arena.intern(second.try_row(schema).unwrap()).unwrap();
        assert_ne!(left, right);
        assert!(!arena.structurally_eq(&left, &arena, &right).unwrap());
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn retained_payload_locator_is_scoped_to_its_row() {
        use crate::row_view::RowBuffer;

        let schema = schema(1, 8);
        let mut first = RowBuffer::new();
        first.try_extend_from_slice(&[0]).unwrap();
        first.try_push_payload(b"first").unwrap();
        let mut second = RowBuffer::new();
        second.try_extend_from_slice(&[0]).unwrap();
        second.try_push_payload(b"second").unwrap();
        let mut arena = ModelRowArena::new();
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
        assert_eq!(
            ProductKey::new(&right, vec![left_a]),
            Err(ModelRowError::WrongOwner)
        );
    }
}
