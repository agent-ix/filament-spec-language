// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed, checked views over canonical model-row bytes (FR-1097-AC-7).

use ix_trace_rs::implements;
use std::ops::Range;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_ROW_OWNER: AtomicU64 = AtomicU64::new(1);
static NEXT_ROW_SCHEMA: AtomicU64 = AtomicU64::new(1);

pub(crate) fn try_next_owner() -> Option<u64> {
    NEXT_ROW_OWNER
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
            next.checked_add(1)
        })
        .ok()
}

/// Stable, layout-issued identity of one immutable row schema.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct RowSchemaId(u64);

/// Owner-local identity of immutable variable-sized value storage.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SegmentId {
    owner: u64,
    index: u64,
}

impl SegmentId {
    /// Construct an owner-scoped segment identity.
    #[must_use]
    pub const fn new(owner: u64, index: u64) -> Self {
        Self { owner, index }
    }

    /// Return the segment owner identity.
    #[must_use]
    pub const fn owner(self) -> u64 {
        self.owner
    }

    /// Return the segment's owner-local index.
    #[must_use]
    pub const fn index(self) -> u64 {
        self.index
    }
}

/// Stable reference to bytes in an owner-held immutable value segment.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SegmentSlice {
    /// Owner-local segment identity.
    pub segment: SegmentId,
    /// Checked byte offset within the segment.
    pub offset: u64,
    /// Checked byte length.
    pub length: u64,
}

/// Canonical row shape used to reject wrong lengths and non-zero padding.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct RowSchema {
    /// Stable schema identity.
    id: RowSchemaId,
    /// Exact encoded row length in bytes.
    byte_len: usize,
    /// Logical bits before the unused high bits and any trailing word padding.
    bit_len: usize,
}

/// Caller-owned row encoding buffer.
#[derive(Debug)]
pub struct RowBuffer {
    owner: Option<u64>,
    bytes: Vec<u8>,
    payloads: Vec<Vec<u8>>,
    payload_locations: Vec<SegmentSlice>,
}

impl Default for RowBuffer {
    fn default() -> Self {
        Self::new()
    }
}

impl RowBuffer {
    /// Create an empty row buffer.
    #[must_use]
    pub fn new() -> Self {
        Self {
            owner: try_next_owner(),
            bytes: Vec::new(),
            payloads: Vec::new(),
            payload_locations: Vec::new(),
        }
    }

    /// Clear bytes from a prior encoding before reuse.
    pub fn clear(&mut self) {
        self.owner = try_next_owner();
        self.bytes.clear();
        self.payloads.clear();
        self.payload_locations.clear();
    }

    /// Reserve and append encoded bytes without panicking on allocation failure.
    pub fn try_extend_from_slice(&mut self, bytes: &[u8]) -> Result<(), RowBufferError> {
        self.bytes
            .try_reserve(bytes.len())
            .map_err(|_| RowBufferError::Allocation)?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }

    /// Retain one ordered variable payload and return its pending row-local
    /// locator. The arena remaps this locator atomically when the row is interned.
    pub fn try_push_payload(&mut self, payload: &[u8]) -> Result<SegmentSlice, RowBufferError> {
        let owner = self.owner.ok_or(RowBufferError::Allocation)?;
        let ordinal = u64::try_from(self.payloads.len()).map_err(|_| RowBufferError::Allocation)?;
        let length = u64::try_from(payload.len()).map_err(|_| RowBufferError::Allocation)?;
        self.payloads
            .try_reserve(1)
            .map_err(|_| RowBufferError::Allocation)?;
        self.payload_locations
            .try_reserve(1)
            .map_err(|_| RowBufferError::Allocation)?;
        let mut retained = Vec::new();
        retained
            .try_reserve_exact(payload.len())
            .map_err(|_| RowBufferError::Allocation)?;
        retained.extend_from_slice(payload);
        let location = SegmentSlice {
            segment: SegmentId::new(owner, ordinal),
            offset: 0,
            length,
        };
        self.payloads.push(retained);
        self.payload_locations.push(location);
        Ok(location)
    }

    /// Validate the pending row schema and payload locators, then lend it
    /// without copying any bytes. The returned view expires with this buffer borrow.
    pub fn try_row(&self, schema: RowSchema) -> Result<RowRef<'_>, RowReadError> {
        match self.owner {
            Some(owner) => RowRef::try_from_parts(
                &self.bytes,
                schema,
                owner,
                &self.payloads,
                &self.payload_locations,
            ),
            None if self.payload_locations.is_empty() => {
                RowRef::try_from_bytes(&self.bytes, schema)
            }
            None => Err(RowReadError::InvalidSchema),
        }
    }

    /// Borrow the currently encoded bytes.
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        &self.bytes
    }

    /// Take the fixed header bytes after validation or handoff is complete.
    #[must_use]
    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }
}

/// A row-buffer growth failure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RowBufferError {
    /// The requested row bytes could not be reserved.
    Allocation,
}

impl RowSchema {
    /// Issue one immutable row schema identity for a checked byte shape.
    pub fn try_new(byte_len: usize, bit_len: usize) -> Result<Self, RowSchemaError> {
        if bit_len.div_ceil(8) > byte_len {
            return Err(RowSchemaError::InvalidShape);
        }
        let id = NEXT_ROW_SCHEMA
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
                next.checked_add(1)
            })
            .map(RowSchemaId)
            .map_err(|_| RowSchemaError::IdentityExhausted)?;
        Ok(Self {
            id,
            byte_len,
            bit_len,
        })
    }

    /// Stable identity issued for this checked shape.
    #[must_use]
    pub const fn id(self) -> RowSchemaId {
        self.id
    }

    /// Exact encoded row length in bytes.
    #[must_use]
    pub const fn byte_len(self) -> usize {
        self.byte_len
    }

    /// Number of logical bits before canonical padding.
    #[must_use]
    pub const fn bit_len(self) -> usize {
        self.bit_len
    }

    /// Bind a field ordinal to this exact layout identity.
    #[must_use]
    pub const fn field_id(self, ordinal: u32) -> FieldId {
        FieldId {
            schema: self.id,
            ordinal,
        }
    }

    fn validate(self, bytes: &[u8]) -> Result<(), RowReadError> {
        let logical = self.bit_len.div_ceil(8);
        if logical > self.byte_len {
            return Err(RowReadError::InvalidSchema);
        }
        if bytes.len() != self.byte_len {
            return Err(RowReadError::InvalidLength);
        }
        let (payload, padding) = bytes.split_at(logical);
        let used = self.bit_len % 8;
        if padding.iter().any(|byte| *byte != 0)
            || (used != 0 && payload.last().is_some_and(|byte| byte >> used != 0))
        {
            return Err(RowReadError::NonCanonicalPadding);
        }
        Ok(())
    }
}

/// Failure while issuing a checked row schema.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RowSchemaError {
    /// Logical bits do not fit in the declared row bytes.
    InvalidShape,
    /// The process exhausted unique row schema identities.
    IdentityExhausted,
}

/// A checked identity for a field in a row layout.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct FieldId {
    schema: RowSchemaId,
    ordinal: u32,
}

impl FieldId {
    /// Return the field ordinal.
    #[must_use]
    pub const fn ordinal(self) -> u32 {
        self.ordinal
    }

    /// Return the schema identity that issued this field handle.
    #[must_use]
    pub const fn schema_id(self) -> RowSchemaId {
        self.schema
    }
}

/// A field selected by a previously validated packed layout.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RowField {
    schema: RowSchemaId,
    id: FieldId,
    range: Range<usize>,
}

impl RowField {
    /// Create a field view from a layout identity and its checked byte range.
    #[must_use]
    pub const fn new(schema: RowSchemaId, id: FieldId, start: usize, end: usize) -> Self {
        Self {
            schema,
            id,
            range: start..end,
        }
    }

    /// Return this field's layout identity.
    #[must_use]
    pub const fn id(&self) -> FieldId {
        self.id
    }
}

/// A read-only view of canonical row bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RowRef<'a> {
    bytes: &'a [u8],
    schema: RowSchema,
    owner: Option<u64>,
    segments: &'a [Vec<u8>],
    payloads: &'a [SegmentSlice],
}

impl<'a> RowRef<'a> {
    /// Validate schema identity, exact length, and canonical padding before borrowing bytes.
    #[implements("FR-1097-AC-7")]
    pub fn try_from_bytes(bytes: &'a [u8], schema: RowSchema) -> Result<Self, RowReadError> {
        schema.validate(bytes)?;
        Ok(Self {
            bytes,
            schema,
            owner: None,
            segments: &[],
            payloads: &[],
        })
    }

    /// Validate a row header and its owner-local payload directory.
    pub(crate) fn try_from_parts(
        bytes: &'a [u8],
        schema: RowSchema,
        owner: u64,
        segments: &'a [Vec<u8>],
        payloads: &'a [SegmentSlice],
    ) -> Result<Self, RowReadError> {
        schema.validate(bytes)?;
        for payload in payloads {
            if payload.segment.owner != owner {
                return Err(RowReadError::InvalidSchema);
            }
            let segment = usize::try_from(payload.segment.index)
                .ok()
                .and_then(|index| segments.get(index))
                .ok_or(RowReadError::InvalidSchema)?;
            let start = usize::try_from(payload.offset).map_err(|_| RowReadError::InvalidSchema)?;
            let length =
                usize::try_from(payload.length).map_err(|_| RowReadError::InvalidSchema)?;
            let end = start
                .checked_add(length)
                .ok_or(RowReadError::InvalidSchema)?;
            if segment.get(start..end).is_none() {
                return Err(RowReadError::InvalidSchema);
            }
        }
        Ok(Self {
            bytes,
            schema,
            owner: Some(owner),
            segments,
            payloads,
        })
    }

    /// Read a checked byte range without copying the row.
    #[implements("FR-1097-AC-7")]
    pub fn read(self, range: Range<usize>) -> Result<ValueRef<'a>, RowReadError> {
        self.bytes
            .get(range)
            .map(ValueRef::Bytes)
            .ok_or(RowReadError::OutOfBounds)
    }

    /// Read a field selected by a validated layout.
    #[implements("FR-1097-AC-7")]
    pub fn read_field(self, field: &RowField) -> Result<ValueRef<'a>, RowReadError> {
        if field.schema != self.schema.id || field.id.schema != self.schema.id {
            return Err(RowReadError::WrongSchema);
        }
        self.read(field.range.clone())
    }

    /// Resolve one row-local payload locator against the owner-held immutable
    /// payload segments. The requested range must stay within the selected payload.
    pub fn payload(self, location: SegmentSlice) -> Result<&'a [u8], RowReadError> {
        if self.owner != Some(location.segment.owner) {
            return Err(RowReadError::InvalidSchema);
        }
        let requested_end = location
            .offset
            .checked_add(location.length)
            .ok_or(RowReadError::InvalidSchema)?;
        let payload = self
            .payloads
            .iter()
            .find(|payload| {
                payload.segment == location.segment
                    && location.offset >= payload.offset
                    && requested_end <= payload.offset.saturating_add(payload.length)
            })
            .ok_or(RowReadError::InvalidSchema)?;
        let segment = usize::try_from(payload.segment.index)
            .ok()
            .and_then(|index| self.segments.get(index))
            .ok_or(RowReadError::InvalidSchema)?;
        let start = usize::try_from(location.offset).map_err(|_| RowReadError::InvalidSchema)?;
        let end = usize::try_from(requested_end).map_err(|_| RowReadError::InvalidSchema)?;
        segment.get(start..end).ok_or(RowReadError::InvalidSchema)
    }

    fn resolve_payload(self, payload: SegmentSlice) -> Result<&'a [u8], RowReadError> {
        let segment = usize::try_from(payload.segment.index)
            .ok()
            .and_then(|index| self.segments.get(index))
            .ok_or(RowReadError::InvalidSchema)?;
        let start = usize::try_from(payload.offset).map_err(|_| RowReadError::InvalidSchema)?;
        let end = payload
            .offset
            .checked_add(payload.length)
            .and_then(|end| usize::try_from(end).ok())
            .ok_or(RowReadError::InvalidSchema)?;
        segment.get(start..end).ok_or(RowReadError::InvalidSchema)
    }

    /// Number of ordered variable payloads retained with this row.
    #[must_use]
    pub const fn payload_count(self) -> usize {
        self.payloads.len()
    }

    /// Borrow one ordered payload by its row-local ordinal.
    pub fn payload_at(self, ordinal: usize) -> Result<&'a [u8], RowReadError> {
        let payload = self
            .payloads
            .get(ordinal)
            .ok_or(RowReadError::InvalidSchema)?;
        self.resolve_payload(*payload)
    }

    /// Return the owner-scoped locator for one ordered payload.
    pub fn payload_locator(self, ordinal: usize) -> Result<SegmentSlice, RowReadError> {
        self.payloads
            .get(ordinal)
            .copied()
            .ok_or(RowReadError::InvalidSchema)
    }

    /// Borrow all canonical row bytes.
    #[must_use]
    pub const fn bytes(self) -> &'a [u8] {
        self.bytes
    }

    /// Return the immutable schema identity validated for this row.
    #[must_use]
    pub const fn schema_id(self) -> RowSchemaId {
        self.schema.id
    }

    /// Full validated layout shape, including stride and logical length.
    #[must_use]
    pub const fn schema(self) -> RowSchema {
        self.schema
    }
}

/// A value borrowed from a row, or a compact inline value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ValueRef<'a> {
    /// A canonical Boolean value.
    Bool(bool),
    /// A canonical signed integer value.
    Integer(&'a [u8]),
    /// An unsigned bounded integer value.
    Unsigned(u128),
    /// Exact IEEE-754 binary32 bits.
    Binary32Bits(u32),
    /// Exact IEEE-754 binary64 bits.
    Binary64Bits(u64),
    /// A canonical rational encoding.
    Rational(&'a [u8]),
    /// Exact decimal coefficient and scale, retaining Exact key semantics.
    Decimal {
        /// Signed coefficient in canonical integer bytes.
        coefficient: &'a [u8],
        /// Decimal scale.
        scale: i32,
    },
    /// Exact rational magnitude together with its checked unit identity.
    Quantity {
        /// Signed rational numerator in canonical integer bytes.
        numerator: &'a [u8],
        /// Positive rational denominator in canonical integer bytes.
        denominator: &'a [u8],
        /// Canonical checked unit identity.
        unit_identity: &'a [u8],
    },
    /// A reference to a checked model clock, including its owning universe.
    ClockReference {
        /// Canonical identity of the clock universe.
        universe: &'a [u8],
        /// Clock's retained text identity.
        text: &'a str,
    },
    /// A UUID in canonical network byte order.
    Uuid(&'a [u8; 16]),
    /// Exact signed nanoseconds from the epoch.
    Timestamp(i128),
    /// A fixed multiword scalar in canonical byte order.
    FixedWords(&'a [u8]),
    /// A validated UTF-8 text value.
    Text(&'a str),
    /// A validated UTF-8 string value, distinct from Exact Text.
    String(&'a str),
    /// An arbitrary byte string.
    Bytes(&'a [u8]),
    /// Canonical JSON object text retained by Exact.
    JsonObject(&'a [u8]),
    /// An enum family identity and declaration-order member ordinal.
    Enumeration {
        /// Canonical family identity.
        family: &'a [u8],
        /// Member ordinal in that family.
        ordinal: u128,
    },
    /// A canonical object or reference identity.
    Reference(&'a [u8]),
    /// A concrete object identity.
    Object(&'a [u8]),
    /// Retained origin or history identity.
    Origin(&'a [u8]),
    /// A value whose optional field is absent.
    Absent,
    /// A present optional value encoded as a borrowed nested value.
    Optional(&'a [u8]),
    /// A canonical record value.
    Record(&'a [u8]),
    /// A canonical tuple value.
    Tuple(&'a [u8]),
    /// A canonical set value.
    Set(&'a [u8]),
    /// A canonical sequence value.
    Sequence(&'a [u8]),
    /// A canonical bag value.
    Bag(&'a [u8]),
    /// A canonical map value.
    Map(&'a [u8]),
    /// A value retained in an immutable owner-held segment.
    Variable {
        /// Checked location within the immutable owner.
        location: SegmentSlice,
        /// Resolved bytes borrowed for this visit only.
        payload: &'a [u8],
    },
    /// A selected variant and its canonical payload.
    Variant {
        /// Checked variant ordinal.
        ordinal: u128,
        /// Canonical variant payload.
        value: &'a [u8],
    },
    /// A checked union declaration, selected member, and ordered payload.
    Union {
        /// Canonical checked declaration identity.
        declaration: &'a [u8],
        /// Selected member ordinal in declaration order.
        member: u128,
        /// Ordered canonical field payload for the selected member.
        payload: &'a [u8],
    },
    /// A dynamic value with an explicit type identity and payload.
    Dynamic {
        /// Canonical dynamic type identity.
        type_identity: &'a [u8],
        /// Canonical value payload.
        value: &'a [u8],
    },
}

/// One selector in a checked path from a field to a nested value.
/// Collection indices are in canonical order, never hash bucket order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ValueSelector {
    /// Record member identified by the checked schema.
    Field(FieldId),
    /// Zero-based tuple, sequence, set or bag position.
    Element(u64),
    /// Key at an ordered map position.
    Key(u64),
    /// Value paired with the key at this map position.
    Mapped(u64),
    /// Present optional, active variant, or dynamic payload.
    Payload,
}

/// A typed child lent by the layout owner, including enough information
/// to descend another level without parsing a private byte encoding.
#[derive(Clone, Copy, Debug)]
pub struct ValueChild<'a> {
    /// Append this selector to the parent path to visit this child's children.
    pub selector: ValueSelector,
    /// Checked value at the selected position.
    pub value: ValueRef<'a>,
    /// Positive count for a bag member, absent for every other member.
    pub multiplicity: Option<std::num::NonZeroU64>,
}

/// A checked row-view failure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RowReadError {
    /// The schema descriptor is invalid.
    InvalidSchema,
    /// The row length differs from its schema.
    InvalidLength,
    /// The row has non-zero canonical padding bits.
    NonCanonicalPadding,
    /// The field belongs to another schema.
    WrongSchema,
    /// The requested byte range lies outside the row.
    OutOfBounds,
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-7")]
    fn row_view_checks_full_word_padding_and_field_schema() {
        let schema = RowSchema::try_new(16, 74).unwrap();
        assert_ne!(schema.id(), RowSchema::try_new(16, 74).unwrap().id());
        let mut data = [0; 16];
        data[9] = 3;
        let row = RowRef::try_from_bytes(&data, schema).unwrap();
        let foreign_schema = RowSchema::try_new(16, 74).unwrap();
        let foreign = RowField::new(foreign_schema.id(), foreign_schema.field_id(0), 0, 1);
        assert_eq!(row.read_field(&foreign), Err(RowReadError::WrongSchema));
        let relabeled = RowField::new(schema.id(), foreign_schema.field_id(0), 0, 1);
        assert_eq!(row.read_field(&relabeled), Err(RowReadError::WrongSchema));
        assert_eq!(row.read(15..17), Err(RowReadError::OutOfBounds));
        for (index, bit) in [(9, 4), (10, 1), (15, 128)] {
            let mut invalid = data;
            invalid[index] |= bit;
            assert_eq!(
                RowRef::try_from_bytes(&invalid, schema),
                Err(RowReadError::NonCanonicalPadding)
            );
        }
        assert_eq!(
            RowRef::try_from_bytes(&data[..10], schema),
            Err(RowReadError::InvalidLength)
        );
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn pending_payloads_are_borrowed_and_owner_scoped() {
        let schema = RowSchema::try_new(1, 8).unwrap();
        let mut first = RowBuffer::new();
        let mut second = RowBuffer::new();
        first.try_extend_from_slice(&[7]).unwrap();
        second.try_extend_from_slice(&[7]).unwrap();
        let first_location = first.try_push_payload(b"payload").unwrap();
        let second_location = second.try_push_payload(b"payload").unwrap();
        assert_eq!(
            first_location.segment.index(),
            second_location.segment.index()
        );
        assert_ne!(
            first_location.segment.owner(),
            second_location.segment.owner()
        );
        let first_row = first.try_row(schema).unwrap();
        let second_row = second.try_row(schema).unwrap();
        assert_eq!(first_row.payload(first_location).unwrap(), b"payload");
        assert_eq!(
            first_row.payload(second_location),
            Err(RowReadError::InvalidSchema)
        );
        assert_eq!(second_row.payload(second_location).unwrap(), b"payload");
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn cleared_buffer_invalidates_prior_payload_locators() {
        let schema = RowSchema::try_new(1, 8).unwrap();
        let mut buffer = RowBuffer::new();
        buffer.try_extend_from_slice(&[1]).unwrap();
        let stale = buffer.try_push_payload(b"old").unwrap();
        buffer.clear();
        buffer.try_extend_from_slice(&[1]).unwrap();
        let current = buffer.try_push_payload(b"new").unwrap();
        assert_eq!(current.segment.index(), stale.segment.index());
        assert_ne!(current.segment.owner(), stale.segment.owner());
        assert_eq!(
            buffer.try_row(schema).unwrap().payload(stale),
            Err(RowReadError::InvalidSchema)
        );
    }
}
