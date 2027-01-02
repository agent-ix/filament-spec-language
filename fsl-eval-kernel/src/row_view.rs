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
    pub(crate) const fn new(owner: u64, index: u64) -> Self {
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
    pub(crate) segment: SegmentId,
    /// Checked byte offset within the segment.
    pub(crate) offset: u64,
    /// Checked byte length.
    pub(crate) length: u64,
}

impl SegmentSlice {
    /// Identity of the segment that owns this range.
    #[must_use]
    pub const fn segment(self) -> SegmentId {
        self.segment
    }

    /// Byte offset issued by the segment owner.
    #[must_use]
    pub const fn offset(self) -> u64 {
        self.offset
    }

    /// Number of bytes in this complete value.
    #[must_use]
    pub const fn length(self) -> u64 {
        self.length
    }

    pub(crate) fn resolve(self, owner: u64, segments: &[Vec<u8>]) -> Result<&[u8], RowReadError> {
        if self.segment.owner != owner {
            return Err(RowReadError::InvalidSchema);
        }
        let segment = usize::try_from(self.segment.index)
            .ok()
            .and_then(|index| segments.get(index))
            .ok_or(RowReadError::InvalidSchema)?;
        let start = usize::try_from(self.offset).map_err(|_| RowReadError::InvalidSchema)?;
        let end = self
            .offset
            .checked_add(self.length)
            .and_then(|end| usize::try_from(end).ok())
            .ok_or(RowReadError::InvalidSchema)?;
        segment.get(start..end).ok_or(RowReadError::InvalidSchema)
    }
}

/// Storage view of a complete layout-issued payload. Equality here means the
/// same encoding under the same schema. Only the layout can interpret that
/// encoding in its containing object, variant and field.
#[derive(Clone, Copy, Debug)]
pub struct ResolvedSegment<'a> {
    schema: RowSchemaId,
    location: SegmentSlice,
    bytes: &'a [u8],
}

impl PartialEq for ResolvedSegment<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.schema == other.schema && self.bytes == other.bytes
    }
}

impl Eq for ResolvedSegment<'_> {}

impl<'a> ResolvedSegment<'a> {
    /// Schema that defines the payload encoding.
    #[must_use]
    pub const fn schema(self) -> RowSchemaId {
        self.schema
    }

    /// Exact source location, valid only in its issuing owner.
    #[must_use]
    pub const fn location(self) -> SegmentSlice {
        self.location
    }

    /// Complete canonical payload, including its layout-owned type information.
    #[must_use]
    pub const fn bytes(self) -> &'a [u8] {
        self.bytes
    }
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
    components: u32,
    requires_issuer: bool,
}

/// Schema-bound identity of a layout-level payload outside the field directory.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct RowComponentId {
    schema: RowSchemaId,
    ordinal: u32,
}

/// Schema-bound identity of one declared object slot in a packed row.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct RowObjectId {
    schema: RowSchemaId,
    ordinal: u32,
}

impl RowObjectId {
    /// Schema identity that issued this object slot.
    #[must_use]
    pub const fn schema_id(self) -> RowSchemaId {
        self.schema
    }

    /// Object slot ordinal in the issuing layout.
    #[must_use]
    pub const fn ordinal(self) -> u32 {
        self.ordinal
    }
}

/// Prepared, schema-bound object-presence descriptor.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct RowObject {
    schema: RowSchemaId,
    id: RowObjectId,
}

/// Active variant selected for a present object in one issuing schema.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct RowVariant<'a> {
    schema: RowSchemaId,
    object: RowObjectId,
    declaration: &'a filament_checked::key::DeclarationKey,
    ordinal: u32,
}

impl<'a> RowVariant<'a> {
    /// Object whose variant is selected by this handle.
    #[must_use]
    pub const fn object(self) -> RowObjectId {
        self.object
    }

    /// Variant ordinal in the issuing object's checked declaration order.
    #[must_use]
    pub const fn ordinal(self) -> u32 {
        self.ordinal
    }

    /// Checked declaration identity selected by this object in the row.
    #[must_use]
    pub const fn declaration(self) -> &'a filament_checked::key::DeclarationKey {
        self.declaration
    }

    /// Schema identity that issued this active variant handle.
    #[must_use]
    pub const fn schema_id(self) -> RowSchemaId {
        self.schema
    }
}

impl RowObject {
    /// Object identity selected by this descriptor.
    #[must_use]
    pub const fn id(self) -> RowObjectId {
        self.id
    }

    /// Schema identity that issued this descriptor.
    #[must_use]
    pub const fn schema_id(self) -> RowSchemaId {
        self.schema
    }
}

/// Publication capability held privately by the layout that prepared a schema.
/// Knowing the public schema alone never confers authority to publish payloads.
#[derive(Debug)]
pub struct PayloadIssuer(RowSchema);

impl PayloadIssuer {
    /// Require layout validation even for a packed row without segments.
    #[implements("FR-1097-AC-7")]
    pub fn try_packed(
        byte_len: usize,
        bit_len: usize,
    ) -> Result<(RowSchema, Self), RowSchemaError> {
        let mut schema = RowSchema::try_new(byte_len, bit_len)?;
        schema.requires_issuer = true;
        Ok((schema, Self(schema)))
    }

    /// Publish fixed bytes after the owning layout has checked every active field.
    #[implements("FR-1097-AC-7")]
    pub fn checked_fixed<'a>(&self, bytes: &'a [u8]) -> Result<RowRef<'a>, RowReadError> {
        let mut row = RowRef::try_from_bytes(bytes, self.0)?;
        row.issued = true;
        Ok(row)
    }

    /// Attach the checked universe of each clock at its payload-relative value offset.
    #[implements("FR-1097-AC-7")]
    pub fn push_checked_payload(
        &self,
        buffer: &mut RowBuffer,
        bytes: &[u8],
        clocks: &[(usize, filament_exact::UniverseId)],
    ) -> Result<SegmentSlice, RowBufferError> {
        let mut retained = Vec::new();
        retained
            .try_reserve_exact(clocks.len())
            .map_err(|_| RowBufferError::Allocation)?;
        retained.extend_from_slice(clocks);
        let mut payload = Vec::new();
        payload
            .try_reserve_exact(bytes.len())
            .map_err(|_| RowBufferError::Allocation)?;
        payload.extend_from_slice(bytes);
        self.push_owned_checked_payload(buffer, payload, retained)
    }

    /// Transfer already reserved bytes and clock offsets into this issuer's row.
    pub fn push_owned_checked_payload(
        &self,
        buffer: &mut RowBuffer,
        bytes: Vec<u8>,
        clocks: Vec<(usize, filament_exact::UniverseId)>,
    ) -> Result<SegmentSlice, RowBufferError> {
        if buffer.last_component.is_some() {
            return Err(RowBufferError::InvalidOrder);
        }
        let location = buffer.append_owned_payload(bytes)?;
        let entry = buffer
            .payload_locations
            .last_mut()
            .ok_or(RowBufferError::InvalidOrder)?;
        entry.clocks = clocks;
        entry.schema = Some(self.0.id());
        Ok(location)
    }

    /// Prepare a fresh schema and its unique payload issuer together.
    pub fn try_new(byte_len: usize, bit_len: usize) -> Result<(RowSchema, Self), RowSchemaError> {
        Self::try_with_components(byte_len, bit_len, 0)
    }

    /// Prepare a schema with a fixed ordered suffix of row-level payloads.
    pub fn try_with_components(
        byte_len: usize,
        bit_len: usize,
        count: u32,
    ) -> Result<(RowSchema, Self), RowSchemaError> {
        let mut schema = RowSchema::try_new(byte_len, bit_len)?;
        schema.components = count;
        Ok((schema, Self(schema)))
    }

    /// Resolve a component once during layout preparation.
    pub fn component(&self, ordinal: u32) -> Result<RowComponentId, RowReadError> {
        if ordinal >= self.0.components {
            return Err(RowReadError::OutOfBounds);
        }
        Ok(RowComponentId {
            schema: self.0.id(),
            ordinal,
        })
    }

    /// Issue a prepared field descriptor for this exact schema.
    ///
    /// Field descriptors are created during layout preparation and then reused
    /// for every row read. The schema owner validates both the field identity
    /// and its byte range before the descriptor can be used.
    pub fn field(&self, id: FieldId, start: usize, end: usize) -> Result<RowField, RowReadError> {
        if id.schema_id() != self.0.id() {
            return Err(RowReadError::WrongSchema);
        }
        if start > end || end > self.0.byte_len() {
            return Err(RowReadError::OutOfBounds);
        }
        Ok(RowField::new(self.0.id(), id, start, end))
    }

    /// Resolve an object identity against this exact schema.
    pub fn object(&self, id: RowObjectId) -> Result<RowObject, RowReadError> {
        if id.schema_id() != self.0.id() {
            return Err(RowReadError::WrongSchema);
        }
        Ok(RowObject {
            schema: self.0.id(),
            id,
        })
    }

    /// Issue an active-variant handle for an object in this exact schema.
    pub fn variant<'a>(
        &self,
        object: RowObjectId,
        declaration: &'a filament_checked::key::DeclarationKey,
        ordinal: u32,
    ) -> Result<RowVariant<'a>, RowReadError> {
        if object.schema_id() != self.0.id() {
            return Err(RowReadError::WrongSchema);
        }
        Ok(RowVariant {
            schema: self.0.id(),
            object,
            declaration,
            ordinal,
        })
    }

    /// Issue a borrowed reference after the layout validates its canonical payload.
    pub fn reference<'a>(
        &self,
        object: &'a str,
        object_type: &'a filament_exact::EffectiveId,
        universe: RowReferenceUniverse<'a>,
        identity: &'a [u8],
    ) -> RowReference<'a> {
        RowReference {
            schema: self.0.id(),
            object,
            object_type,
            universe,
            identity,
        }
    }

    /// Append the next semantically validated component after all field payloads.
    /// Even an empty component occupies its declared slot.
    pub fn push_component(
        &self,
        buffer: &mut RowBuffer,
        id: RowComponentId,
        bytes: &[u8],
    ) -> Result<(), RowBufferError> {
        let mut owned = Vec::new();
        owned
            .try_reserve_exact(bytes.len())
            .map_err(|_| RowBufferError::Allocation)?;
        owned.extend_from_slice(bytes);
        self.push_owned_component(buffer, id, owned)
    }

    /// Transfer an already reserved graph component into its checked slot.
    pub fn push_owned_component(
        &self,
        buffer: &mut RowBuffer,
        id: RowComponentId,
        bytes: Vec<u8>,
    ) -> Result<(), RowBufferError> {
        if id.schema != self.0.id()
            || buffer
                .last_component
                .is_some_and(|last| last.schema != id.schema)
            || buffer.issued_for.is_some_and(|schema| schema != id.schema)
        {
            return Err(RowBufferError::WrongSchema);
        }
        if id.ordinal != buffer.last_component.map_or(0, |last| last.ordinal + 1) {
            return Err(RowBufferError::InvalidOrder);
        }
        buffer.append_owned_payload(bytes)?;
        buffer.last_component = Some(id);
        Ok(())
    }

    /// Mark a completed, semantically validated encoding for publication.
    /// Any subsequent buffer mutation invalidates this assertion.
    pub fn finish(&self, buffer: &mut RowBuffer) -> Result<(), RowReadError> {
        if buffer
            .issued_for
            .is_some_and(|schema| schema != self.0.id())
            || buffer
                .last_component
                .is_some_and(|id| id.schema != self.0.id())
        {
            return Err(RowReadError::WrongSchema);
        }
        if buffer.last_component.map_or(0, |id| id.ordinal + 1) != self.0.components {
            return Err(RowReadError::InvalidSchema);
        }
        if buffer
            .payload_locations
            .iter()
            .any(|entry| entry.schema.is_some_and(|schema| schema != self.0.id()))
        {
            return Err(RowReadError::WrongSchema);
        }
        self.0.validate(&buffer.bytes)?;
        buffer.issued_for = Some(self.0.id());
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PayloadEntry {
    pub(crate) location: SegmentSlice,
    pub(crate) schema: Option<RowSchemaId>,
    pub(crate) clocks: Vec<(usize, filament_exact::UniverseId)>,
}

impl PayloadEntry {
    pub(crate) fn clock_capacity_bytes(&self) -> usize {
        self.clocks
            .capacity()
            .saturating_mul(size_of::<(usize, filament_exact::UniverseId)>())
    }
}

/// Caller-owned row encoding buffer.
#[derive(Debug)]
pub struct RowBuffer {
    issued_for: Option<RowSchemaId>,
    last_component: Option<RowComponentId>,
    owner: Option<u64>,
    bytes: Vec<u8>,
    payloads: Vec<Vec<u8>>,
    payload_locations: Vec<PayloadEntry>,
}

impl Default for RowBuffer {
    fn default() -> Self {
        Self::new()
    }
}

impl RowBuffer {
    /// Transfer the fixed header from a writer before its final validation.
    pub fn replace_header(&mut self, bytes: Vec<u8>) {
        self.issued_for = None;
        self.bytes = bytes;
    }

    /// Reserve space for one payload's directory entry. Admission sees the
    /// peak before growth and the settled directory capacity after growth.
    pub fn reserve_payload_directory<E: From<RowBufferError>>(
        &mut self,
        mut admit: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<(), E> {
        fn reserve<T, E: From<RowBufferError>>(
            entries: &mut Vec<T>,
            other_bytes: usize,
            admit: &mut impl FnMut(usize) -> Result<(), E>,
        ) -> Result<(), E> {
            if entries.len() == entries.capacity() {
                let wanted = entries.capacity().saturating_mul(2).max(4);
                admit(other_bytes.saturating_add(
                    (entries.capacity().saturating_add(wanted)).saturating_mul(size_of::<T>()),
                ))?;
                entries
                    .try_reserve_exact(wanted - entries.len())
                    .map_err(|_| RowBufferError::Allocation)?;
            }
            Ok(())
        }
        reserve(
            &mut self.payloads,
            self.payload_locations
                .capacity()
                .saturating_mul(size_of::<PayloadEntry>()),
            &mut admit,
        )?;
        let segments = self
            .payloads
            .capacity()
            .saturating_mul(size_of::<Vec<u8>>());
        reserve(&mut self.payload_locations, segments, &mut admit)?;
        admit(
            segments.saturating_add(
                self.payload_locations
                    .capacity()
                    .saturating_mul(size_of::<PayloadEntry>()),
            ),
        )
    }
    /// Create an empty row buffer.
    #[must_use]
    pub fn new() -> Self {
        Self {
            issued_for: None,
            last_component: None,
            owner: try_next_owner(),
            bytes: Vec::new(),
            payloads: Vec::new(),
            payload_locations: Vec::new(),
        }
    }

    /// Clear bytes from a prior encoding before reuse.
    pub fn clear(&mut self) {
        self.issued_for = None;
        self.last_component = None;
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
        self.issued_for = None;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }

    /// Retain one ordered variable payload and return its pending row-local
    /// locator. The arena remaps this locator atomically when the row is interned.
    pub fn try_push_payload(&mut self, payload: &[u8]) -> Result<SegmentSlice, RowBufferError> {
        if self.last_component.is_some() {
            return Err(RowBufferError::InvalidOrder);
        }
        self.append_payload(payload)
    }

    fn append_payload(&mut self, payload: &[u8]) -> Result<SegmentSlice, RowBufferError> {
        let mut retained = Vec::new();
        retained
            .try_reserve_exact(payload.len())
            .map_err(|_| RowBufferError::Allocation)?;
        retained.extend_from_slice(payload);
        self.append_owned_payload(retained)
    }

    fn append_owned_payload(&mut self, payload: Vec<u8>) -> Result<SegmentSlice, RowBufferError> {
        let owner = self.owner.ok_or(RowBufferError::Allocation)?;
        let ordinal = u64::try_from(self.payloads.len()).map_err(|_| RowBufferError::Allocation)?;
        let length = u64::try_from(payload.len()).map_err(|_| RowBufferError::Allocation)?;
        self.payloads
            .try_reserve(1)
            .map_err(|_| RowBufferError::Allocation)?;
        self.payload_locations
            .try_reserve(1)
            .map_err(|_| RowBufferError::Allocation)?;
        let location = SegmentSlice {
            segment: SegmentId::new(owner, ordinal),
            offset: 0,
            length,
        };
        self.issued_for = None;
        self.payloads.push(payload);
        self.payload_locations.push(PayloadEntry {
            location,
            schema: None,
            clocks: Vec::new(),
        });
        Ok(location)
    }

    /// Validate the pending row schema and payload locators, then lend it
    /// without copying any bytes. The returned view expires with this buffer borrow.
    pub fn try_row(&self, schema: RowSchema) -> Result<RowRef<'_>, RowReadError> {
        if self.issued_for.is_some_and(|issued| issued != schema.id()) {
            return Err(RowReadError::WrongSchema);
        }
        match self.owner {
            Some(owner) => RowRef::try_from_parts(
                &self.bytes,
                schema,
                owner,
                &self.payloads,
                &self.payload_locations,
                self.issued_for == Some(schema.id()),
            ),
            None if self.payload_locations.is_empty() => {
                let mut row = RowRef::try_from_bytes(&self.bytes, schema)?;
                row.issued = self.issued_for == Some(schema.id());
                Ok(row)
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

/// A row-buffer allocation or component binding failure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RowBufferError {
    /// The requested row bytes could not be reserved.
    Allocation,
    /// Component and buffer must belong to the preparing layout.
    WrongSchema,
    /// Append field payloads first, followed by each component in order.
    InvalidOrder,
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
            components: 0,
            requires_issuer: false,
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

    /// Bind an object slot ordinal to this exact layout identity.
    #[must_use]
    pub const fn object_id(self, ordinal: u32) -> RowObjectId {
        RowObjectId {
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
    /// Create a field view inside the row-view implementation.
    #[must_use]
    pub(crate) const fn new(schema: RowSchemaId, id: FieldId, start: usize, end: usize) -> Self {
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

    /// Return the schema identity that issued this prepared descriptor.
    #[must_use]
    pub const fn schema_id(&self) -> RowSchemaId {
        self.schema
    }
}

/// A read-only view of canonical row bytes.
#[derive(Clone, Copy, Debug)]
pub struct RowRef<'a> {
    issued: bool,
    bytes: &'a [u8],
    schema: RowSchema,
    owner: Option<u64>,
    segments: &'a [Vec<u8>],
    payloads: &'a [PayloadEntry],
}

impl PartialEq for RowRef<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.issued == other.issued
            && self.schema == other.schema
            && self.owner == other.owner
            && (std::ptr::eq(self.bytes, other.bytes) || self.bytes == other.bytes)
            && (std::ptr::eq(self.segments, other.segments) || self.segments == other.segments)
            && (std::ptr::eq(self.payloads, other.payloads) || self.payloads == other.payloads)
    }
}

impl Eq for RowRef<'_> {}

/// An owned C1 row snapshot, including its schema-issued payload directory.
///
/// The snapshot keeps the owner-scoped segment identities together with their
/// bytes, so a reopened row preserves the exact value references issued by C1.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RetainedRow {
    issued: bool,
    bytes: Vec<u8>,
    schema: RowSchema,
    owner: Option<u64>,
    segments: Vec<Vec<u8>>,
    payloads: Vec<PayloadEntry>,
}

impl RetainedRow {
    /// Make a fallible complete copy of this snapshot.
    pub fn try_clone(&self) -> Result<Self, RowBufferError> {
        self.row().map_err(|_| RowBufferError::WrongSchema)?.retain()
    }

    /// Reopen the complete snapshot as a checked row view.
    pub fn row(&self) -> Result<RowRef<'_>, RowReadError> {
        match self.owner {
            Some(owner) => RowRef::try_from_parts(
                &self.bytes,
                self.schema,
                owner,
                &self.segments,
                &self.payloads,
                self.issued,
            ),
            None => RowRef::try_from_bytes(&self.bytes, self.schema),
        }
    }
}

impl<'a> RowRef<'a> {
    /// Check the original storage loan, including its indirect value directory.
    #[implements("FR-1097-AC-7")]
    pub(crate) fn same_source(self, other: RowRef<'_>) -> bool {
        self.issued == other.issued
            && self.schema == other.schema
            && self.owner == other.owner
            && std::ptr::eq(self.bytes, other.bytes)
            && std::ptr::eq(self.segments, other.segments)
            && std::ptr::eq(self.payloads, other.payloads)
    }

    /// Validate schema identity, exact length, and canonical padding before borrowing bytes.
    #[implements("FR-1097-AC-7")]
    pub fn try_from_bytes(bytes: &'a [u8], schema: RowSchema) -> Result<Self, RowReadError> {
        schema.validate(bytes)?;
        Ok(Self {
            bytes,
            schema,
            issued: false,
            owner: None,
            segments: &[],
            payloads: &[],
        })
    }

    /// Bytes of the complete snapshot arrays copied by `Self::retain`.
    pub fn retention_bytes(self) -> Option<usize> {
        let mut bytes = self.bytes.len().checked_add(
            self.segments.len().checked_mul(std::mem::size_of::<Vec<u8>>())?,
        )?.checked_add(
            self.payloads.len().checked_mul(std::mem::size_of::<PayloadEntry>())?,
        )?;
        for segment in self.segments {
            bytes = bytes.checked_add(segment.len())?;
        }
        for payload in self.payloads {
            bytes = bytes.checked_add(std::mem::size_of_val(payload.clocks.as_slice()))?;
        }
        Some(bytes)
    }

    /// Retain the complete issued row, including every indirect payload.
    pub fn retain(self) -> Result<RetainedRow, RowBufferError> {
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(self.bytes.len()).map_err(|_| RowBufferError::Allocation)?;
        bytes.extend_from_slice(self.bytes);
        let mut segments = Vec::new();
        segments.try_reserve_exact(self.segments.len()).map_err(|_| RowBufferError::Allocation)?;
        for segment in self.segments {
            let mut copy = Vec::new();
            copy.try_reserve_exact(segment.len()).map_err(|_| RowBufferError::Allocation)?;
            copy.extend_from_slice(segment);
            segments.push(copy);
        }
        let mut payloads = Vec::new();
        payloads.try_reserve_exact(self.payloads.len()).map_err(|_| RowBufferError::Allocation)?;
        for payload in self.payloads {
            let mut clocks = Vec::new();
            clocks.try_reserve_exact(payload.clocks.len()).map_err(|_| RowBufferError::Allocation)?;
            clocks.extend(payload.clocks.iter().cloned());
            payloads.push(PayloadEntry { location: payload.location, schema: payload.schema, clocks });
        }
        Ok(RetainedRow { issued: self.issued, bytes, schema: self.schema, owner: self.owner, segments, payloads })
    }

    /// Validate a row header and its owner-local payload directory.
    pub(crate) fn try_from_parts(
        bytes: &'a [u8],
        schema: RowSchema,
        owner: u64,
        segments: &'a [Vec<u8>],
        payloads: &'a [PayloadEntry],
        issued: bool,
    ) -> Result<Self, RowReadError> {
        schema.validate(bytes)?;
        for payload in payloads {
            payload.location.resolve(owner, segments)?;
        }
        Ok(Self {
            bytes,
            schema,
            issued,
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
        self.payloads
            .iter()
            .find(|payload| {
                payload.location.segment == location.segment
                    && location.offset >= payload.location.offset
                    && requested_end
                        <= payload
                            .location
                            .offset
                            .saturating_add(payload.location.length)
            })
            .ok_or(RowReadError::InvalidSchema)?;
        location.resolve(
            self.owner.ok_or(RowReadError::InvalidSchema)?,
            self.segments,
        )
    }

    /// True only when the owning layout finished the complete encoding.
    #[must_use]
    pub const fn issued_by_layout(self) -> bool {
        self.issued
    }

    /// Raw pending buffers may be inspected for validation. Only a completed
    /// layout encoding or a retained row can publish variable payloads.
    pub fn check_publication(self) -> Result<(), RowReadError> {
        if self.issued
            || (!self.schema.requires_issuer
                && self.payloads.is_empty()
                && self.schema.components == 0)
        {
            Ok(())
        } else {
            Err(RowReadError::InvalidSchema)
        }
    }

    /// Resolve a prepared row component without consulting a field offset.
    pub fn component(self, id: RowComponentId) -> Result<ResolvedSegment<'a>, RowReadError> {
        if id.schema != self.schema_id() {
            return Err(RowReadError::WrongSchema);
        }
        let from_end = self
            .schema
            .components
            .checked_sub(id.ordinal)
            .and_then(|distance| usize::try_from(distance).ok())
            .ok_or(RowReadError::InvalidSchema)?;
        let index = self
            .payload_count()
            .checked_sub(from_end)
            .ok_or(RowReadError::InvalidSchema)?;
        self.resolved_segment(index)
    }

    /// Borrow a complete value for retention through CanonicalSegments.
    pub fn payload_value(self, ordinal: usize) -> Result<ValueRef<'a>, RowReadError> {
        self.resolved_segment(ordinal).map(ValueRef::Variable)
    }

    fn resolved_segment(self, ordinal: usize) -> Result<ResolvedSegment<'a>, RowReadError> {
        self.check_publication()?;
        let location = self.payload_locator(ordinal)?;
        Ok(ResolvedSegment {
            schema: self.schema_id(),
            location,
            bytes: self.payload_at(ordinal)?,
        })
    }

    /// Number of ordered variable payloads retained with this row.
    #[must_use]
    pub const fn payload_count(self) -> usize {
        self.payloads.len()
    }

    /// Checked clock occurrences belonging to this payload, including pending updates.
    #[implements("FR-1097-AC-7")]
    pub fn payload_clocks(
        self,
        ordinal: usize,
    ) -> Result<&'a [(usize, filament_exact::UniverseId)], RowReadError> {
        let entry = self
            .payloads
            .get(ordinal)
            .ok_or(RowReadError::InvalidSchema)?;
        if entry.schema.is_some_and(|id| id != self.schema.id()) {
            return Err(RowReadError::WrongSchema);
        }
        Ok(&entry.clocks)
    }

    /// Borrow one ordered payload by its row-local ordinal.
    pub fn payload_at(self, ordinal: usize) -> Result<&'a [u8], RowReadError> {
        let payload = self
            .payloads
            .get(ordinal)
            .ok_or(RowReadError::InvalidSchema)?;
        payload.location.resolve(
            self.owner.ok_or(RowReadError::InvalidSchema)?,
            self.segments,
        )
    }

    /// Return the owner-scoped locator for one ordered payload.
    pub fn payload_locator(self, ordinal: usize) -> Result<SegmentSlice, RowReadError> {
        self.payloads
            .get(ordinal)
            .map(|entry| entry.location)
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

/// A checked reference universe borrowed from the prepared layout.
#[derive(Clone, Copy, Debug)]
pub enum RowReferenceUniverse<'a> {
    /// The structural universe node of an admitted reference.
    Node(&'a filament_exact::NodeKey),
    /// The structural node of a checked model's normalized universe.
    Model(fsl_foundation::node_wire::TextNodeIdentity<'a, 3>),
}

/// Complete reference identity resolved by the row's checker.
#[derive(Clone, Copy, Debug)]
pub struct RowReference<'a> {
    schema: RowSchemaId,
    object: &'a str,
    object_type: &'a filament_exact::EffectiveId,
    universe: RowReferenceUniverse<'a>,
    identity: &'a [u8],
}

impl<'a> RowReference<'a> {
    /// The schema whose checked reference descriptor issued this view.
    pub const fn schema_id(self) -> RowSchemaId {
        self.schema
    }

    /// The authored UTF-8 object identity.
    pub const fn object(self) -> &'a str {
        self.object
    }

    /// The checked effective type of the referenced object.
    pub const fn object_type(self) -> &'a filament_exact::EffectiveId {
        self.object_type
    }

    /// Emit the admitted universe through the shared structural node projection.
    pub fn project_universe<S: fsl_foundation::node_wire::NodeIdentitySink>(
        self,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        match self.universe {
            RowReferenceUniverse::Node(node) => {
                fsl_foundation::node_wire::project_node_key(node, sink)
            }
            RowReferenceUniverse::Model(node) => node.project(sink),
        }
    }

    /// The validated canonical row identity of the complete reference.
    pub const fn identity_bytes(self) -> &'a [u8] {
        self.identity
    }
}

impl PartialEq for RowReference<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity
    }
}

impl Eq for RowReference<'_> {}

/// A value borrowed from a row, or a compact inline value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ValueRef<'a> {
    /// A canonical Boolean value.
    Bool(bool),
    /// A canonical signed integer value.
    Integer(&'a [u8]),
    /// Signed bounded integer decoded from a packed rank without allocating.
    BoundedInteger {
        /// Checked lower endpoint retained by the prepared layout.
        lower: &'a filament_exact::Integer,
        /// Unsigned rank above `lower`, decoded from the row.
        offset: u64,
    },
    /// An unsigned bounded integer value.
    Unsigned(u128),
    /// Exact IEEE-754 binary32 bits.
    Binary32Bits(u32),
    /// Exact IEEE-754 binary64 bits.
    Binary64Bits(u64),
    /// An exact rational value with separately borrowed canonical integer parts.
    Rational {
        /// Signed numerator in canonical integer bytes.
        numerator: &'a [u8],
        /// Positive denominator in canonical integer bytes.
        denominator: &'a [u8],
    },
    /// Exact decimal coefficient and scale, retaining Exact key semantics.
    Decimal {
        /// Signed coefficient in canonical integer bytes.
        coefficient: &'a [u8],
        /// Nonnegative scale of the exact Decimal representation.
        scale: u32,
    },
    /// Exact rational magnitude together with its checked unit identity.
    Quantity {
        /// Signed rational numerator in canonical integer bytes.
        numerator: &'a [u8],
        /// Positive rational denominator in canonical integer bytes.
        denominator: &'a [u8],
        /// Canonical checked unit identity.
        unit_identity: &'a filament_exact::UnitId,
    },
    /// A reference to a checked model clock, including its owning universe.
    ClockReference {
        /// Canonical identity of the clock universe.
        universe: &'a filament_exact::UniverseId,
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
    /// A checked reference with its full typed, borrowed identity.
    Reference(RowReference<'a>),
    /// A concrete object identity.
    Object(&'a [u8]),
    /// Retained origin or history identity.
    Origin(&'a [u8]),
    /// A value whose optional field is absent.
    Absent,
    /// A present field slot containing explicit null.
    Null,
    /// A present optional value's checked presence state.
    Optional {
        /// Whether a nested value is present.
        has_value: bool,
    },
    /// A fixed-width optional value's checked presence state.
    FixedOptional {
        /// Whether a nested fixed value is present.
        has_value: bool,
    },
    /// A canonical record value with its owning declaration identity.
    Record {
        /// Canonical checked declaration identity.
        declaration: &'a [u8],
    },
    /// A canonical tuple value with its owning declaration identity.
    Tuple {
        /// Canonical checked declaration identity.
        declaration: &'a [u8],
    },
    /// A canonical collection's checked kind and retained member count.
    Collection {
        /// Exact declared collection kind.
        kind: filament_exact::CollectionKind,
        /// Number of active members.
        length: u64,
    },
    /// A canonical map's retained entry count.
    Map {
        /// Number of retained key/value pairs.
        length: u64,
    },
    /// A fixed-width collection's checked kind and retained member count.
    FixedCollection {
        /// Exact declared collection kind.
        kind: filament_exact::CollectionKind,
        /// Number of active members in the row.
        length: u64,
    },
    /// A fixed-width map's retained entry count.
    FixedMap { length: u64 },
    /// A value retained in an immutable owner-held segment.
    Variable(ResolvedSegment<'a>),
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
    /// Original checked record field declaration for a `Field` selector.
    /// This is present for required, absent, and null field values.
    pub member: Option<&'a filament_semantic_value::declaration::FieldDeclaration>,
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
    fn row_ref_equality_keeps_structural_semantics_across_allocations() {
        let schema = RowSchema::try_new(1, 8).unwrap();
        let left_header = [7];
        let same_header = [7];
        let left_segment = vec![1, 2, 3];
        let equal_segment = vec![1, 2, 3];
        let changed_segment = vec![1, 2, 4];
        let other_owner_segment = vec![1, 2, 3];
        let location = SegmentSlice {
            segment: SegmentId::new(42, 0),
            offset: 0,
            length: 3,
        };
        let payloads = [PayloadEntry {
            location,
            schema: None,
            clocks: vec![],
        }];
        let equal_payloads = [PayloadEntry {
            location,
            schema: None,
            clocks: vec![],
        }];
        let left_segments = [left_segment];
        let equal_segments = [equal_segment];
        let changed_segments = [changed_segment];
        let other_owner_segments = [other_owner_segment];
        let other_owner_payloads = [PayloadEntry {
            location: SegmentSlice {
                segment: SegmentId::new(43, 0),
                ..location
            },
            schema: None,
            clocks: vec![],
        }];
        let left =
            RowRef::try_from_parts(&left_header, schema, 42, &left_segments, &payloads, true)
                .unwrap();
        let same_owner_copy = RowRef::try_from_parts(
            &same_header,
            schema,
            42,
            &equal_segments,
            &equal_payloads,
            true,
        )
        .unwrap();
        let changed_payload =
            RowRef::try_from_parts(&same_header, schema, 42, &changed_segments, &payloads, true)
                .unwrap();
        let other_owner = RowRef::try_from_parts(
            &same_header,
            schema,
            43,
            &other_owner_segments,
            &other_owner_payloads,
            true,
        )
        .unwrap();
        let different_header = RowRef::try_from_bytes(&[8], schema).unwrap();

        assert_eq!(left, same_owner_copy);
        assert_ne!(left, changed_payload);
        assert_ne!(left, other_owner);
        assert_ne!(left, different_header);
    }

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

    #[test]
    #[trace("FR-1097-AC-7")]
    fn retained_row_keeps_payload_directory_custody() {
        let schema = RowSchema::try_new(1, 8).unwrap();
        let mut buffer = RowBuffer::new();
        buffer.try_extend_from_slice(&[0]).unwrap();
        let location = buffer.try_push_payload(b"first value").unwrap();
        let retained = buffer.try_row(schema).unwrap().retain().unwrap();
        buffer.clear();
        let row = retained.row().unwrap();
        assert_eq!(row.payload(location).unwrap(), b"first value");
        assert_eq!(row.payload_at(0).unwrap(), b"first value");
    }
}
