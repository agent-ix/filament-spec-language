// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed, checked views over canonical model-row bytes (FR-1097-AC-7).

use ix_trace_rs::implements;
use std::ops::Range;

/// Stable identity of one immutable row schema.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct RowSchemaId(pub u128);

/// Owner-local identity of immutable variable-sized value storage.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SegmentId(pub u64);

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
    pub id: RowSchemaId,
    /// Exact encoded row length in bytes.
    pub byte_len: usize,
    /// Logical bits before the unused high bits and any trailing word padding.
    pub bit_len: usize,
}

/// Caller-owned row encoding buffer.
#[derive(Debug, Default)]
pub struct RowBuffer {
    bytes: Vec<u8>,
}

impl RowBuffer {
    /// Create an empty row buffer.
    #[must_use]
    pub const fn new() -> Self {
        Self { bytes: Vec::new() }
    }

    /// Clear bytes from a prior encoding before reuse.
    pub fn clear(&mut self) {
        self.bytes.clear();
    }

    /// Reserve and append encoded bytes without panicking on allocation failure.
    pub fn try_extend_from_slice(&mut self, bytes: &[u8]) -> Result<(), RowBufferError> {
        self.bytes
            .try_reserve(bytes.len())
            .map_err(|_| RowBufferError::Allocation)?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }

    /// Borrow the currently encoded bytes.
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        &self.bytes
    }
}

/// A row-buffer growth failure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RowBufferError {
    /// The requested row bytes could not be reserved.
    Allocation,
}

impl RowSchema {
    /// Construct a row schema descriptor.
    #[must_use]
    pub const fn new(id: RowSchemaId, byte_len: usize, bit_len: usize) -> Self {
        Self {
            id,
            byte_len,
            bit_len,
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

/// A checked identity for a field in a row layout.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct FieldId(u32);

impl FieldId {
    /// Construct a field identity from its checked layout ordinal.
    #[must_use]
    pub const fn new(ordinal: u32) -> Self {
        Self(ordinal)
    }

    /// Return the field ordinal.
    #[must_use]
    pub const fn ordinal(self) -> u32 {
        self.0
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
}

impl<'a> RowRef<'a> {
    /// Validate schema identity, exact length, and canonical padding before borrowing bytes.
    #[implements("FR-1097-AC-7")]
    pub fn try_from_bytes(bytes: &'a [u8], schema: RowSchema) -> Result<Self, RowReadError> {
        schema.validate(bytes)?;
        Ok(Self { bytes, schema })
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
        if field.schema != self.schema.id {
            return Err(RowReadError::WrongSchema);
        }
        self.read(field.range.clone())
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
    /// A fixed multiword scalar in canonical byte order.
    FixedWords(&'a [u8]),
    /// A validated UTF-8 text value.
    Text(&'a str),
    /// An arbitrary byte string.
    Bytes(&'a [u8]),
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
        let schema = RowSchema::new(RowSchemaId(1), 16, 74);
        let mut data = [0; 16];
        data[9] = 3;
        let row = RowRef::try_from_bytes(&data, schema).unwrap();
        let foreign = RowField::new(RowSchemaId(2), FieldId::new(0), 0, 1);
        assert_eq!(row.read_field(&foreign), Err(RowReadError::WrongSchema));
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
}
