// SPDX-License-Identifier: AGPL-3.0-or-later
//! Content index over the row arena's own backing segments.

use super::{CanonicalSegments, ModelRowArena, ModelRowError, ROW_SEGMENT_BYTES};
use crate::row_view::{RowRef, RowSchemaId, SegmentId, SegmentSlice, ValueRef};
use std::collections::HashMap;

#[derive(Debug)]
struct Entry {
    schema: RowSchemaId,
    location: SegmentSlice,
    hash: u64,
    previous: Option<usize>,
}

// The append order doubles as a log for aborting an unpublished row. Each
// collision chain is newest first, so rollback never allocates.
#[derive(Debug, Default)]
pub(super) struct ValueIndex {
    heads: HashMap<u64, usize>,
    entries: Vec<Entry>,
}

impl ValueIndex {
    pub(super) fn capacity_bytes(&self) -> usize {
        self.heads
            .capacity()
            .saturating_mul(size_of::<(u64, usize)>())
            .saturating_add(self.entries.capacity().saturating_mul(size_of::<Entry>()))
    }

    fn rollback(&mut self, count: usize) {
        while self.entries.len() > count {
            let Some(entry) = self.entries.pop() else {
                break;
            };
            if let Some(previous) = entry.previous {
                self.heads.insert(entry.hash, previous);
            } else {
                self.heads.remove(&entry.hash);
            }
        }
    }
}

impl CanonicalSegments for ModelRowArena {
    fn with_segment<R>(
        &self,
        location: SegmentSlice,
        visit: impl FnOnce(&[u8]) -> R,
    ) -> Result<R, ModelRowError> {
        if location.segment.owner() != self.owner {
            return Err(ModelRowError::WrongOwner);
        }
        // Offsets increase strictly, including for empty values. Require an
        // exact issued extent, never an arbitrary subrange or a row header.
        let index = self
            .values
            .entries
            .binary_search_by_key(&(location.segment.index(), location.offset), |entry| {
                (entry.location.segment.index(), entry.location.offset)
            })
            .map_err(|_| ModelRowError::InvalidPath)?;
        if self.values.entries[index].location != location {
            return Err(ModelRowError::InvalidPath);
        }
        Ok(visit(location.resolve(self.owner, &self.segments)?))
    }

    fn intern_value(&mut self, value: ValueRef<'_>) -> Result<SegmentSlice, ModelRowError> {
        let ValueRef::Variable(value) = value else {
            return Err(ModelRowError::UnsupportedDomain);
        };
        let bytes = value.bytes();
        let hash = (self.hash)(bytes);
        let previous = self.values.heads.get(&hash).copied();
        let mut cursor = previous;
        while let Some(index) = cursor {
            let entry = &self.values.entries[index];
            if entry.schema == value.schema()
                && entry.location.resolve(self.owner, &self.segments)? == bytes
            {
                return Ok(entry.location);
            }
            cursor = entry.previous;
        }
        self.values
            .entries
            .try_reserve(1)
            .map_err(|_| ModelRowError::Allocation)?;
        self.values
            .heads
            .try_reserve(usize::from(previous.is_none()))
            .map_err(|_| ModelRowError::Allocation)?;
        let location = self.append_bytes(bytes)?;
        self.values.heads.insert(hash, self.values.entries.len());
        self.values.entries.push(Entry {
            schema: value.schema(),
            hash,
            previous,
            location,
        });
        Ok(location)
    }
}

pub(super) struct RowStorageCheckpoint {
    segments: usize,
    tail: usize,
    values: usize,
    directory: usize,
}

impl ModelRowArena {
    pub(super) fn checkpoint_row_storage(&self) -> RowStorageCheckpoint {
        RowStorageCheckpoint {
            segments: self.segments.len(),
            tail: self.segments.last().map_or(0, Vec::len),
            values: self.values.entries.len(),
            directory: self.payloads.len(),
        }
    }

    pub(super) fn rollback_row_storage(&mut self, checkpoint: RowStorageCheckpoint) {
        self.payloads.truncate(checkpoint.directory);
        self.values.rollback(checkpoint.values);
        self.segments.truncate(checkpoint.segments);
        if let Some(last) = self.segments.last_mut() {
            last.truncate(checkpoint.tail);
        }
    }

    pub(super) fn append_contents(
        &mut self,
        row: RowRef<'_>,
    ) -> Result<SegmentSlice, ModelRowError> {
        for ordinal in 0..row.payload_count() {
            let location = self.intern_value(row.payload_value(ordinal)?)?;
            let bindings = row.payload_clocks(ordinal)?;
            let mut clocks = Vec::new();
            clocks
                .try_reserve_exact(bindings.len())
                .map_err(|_| ModelRowError::Allocation)?;
            clocks.extend_from_slice(bindings);
            self.payloads.push(crate::row_view::PayloadEntry {
                location,
                schema: Some(row.schema_id()),
                clocks,
            });
        }
        self.append_bytes(row.bytes())
    }

    fn append_bytes(&mut self, bytes: &[u8]) -> Result<SegmentSlice, ModelRowError> {
        let required = bytes.len().max(1);
        let length = u64::try_from(bytes.len()).map_err(|_| ModelRowError::OffsetOverflow)?;
        if self
            .segments
            .last()
            .is_none_or(|last| last.capacity() - last.len() < required)
        {
            let mut segment = Vec::new();
            segment
                .try_reserve_exact(required.max(ROW_SEGMENT_BYTES))
                .map_err(|_| ModelRowError::Allocation)?;
            self.segments
                .try_reserve(1)
                .map_err(|_| ModelRowError::Allocation)?;
            self.segments.push(segment);
        }
        let index =
            u64::try_from(self.segments.len() - 1).map_err(|_| ModelRowError::OffsetOverflow)?;
        let segment = self.segments.last_mut().ok_or(ModelRowError::UnknownRow)?;
        let offset = u64::try_from(segment.len()).map_err(|_| ModelRowError::OffsetOverflow)?;
        if bytes.is_empty() {
            segment.push(0);
        } else {
            segment.extend_from_slice(bytes);
        }
        Ok(SegmentSlice {
            segment: SegmentId::new(self.owner, index),
            offset,
            length,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::row_view::{PayloadIssuer, RowBuffer, RowReadError};
    use ix_trace_rs::trace;

    fn pending(header: u8, payloads: &[&[u8]]) -> RowBuffer {
        let mut buffer = RowBuffer::new();
        buffer.try_extend_from_slice(&[header]).unwrap();
        for payload in payloads {
            buffer.try_push_payload(payload).unwrap();
        }
        buffer
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn components_follow_fields_in_one_owner_checked_directory() {
        use crate::row_view::RowBufferError;
        let (schema, issuer) = PayloadIssuer::try_with_components(1, 8, 2).unwrap();
        let (_, sibling) = PayloadIssuer::try_with_components(1, 8, 2).unwrap();
        let first = issuer.component(0).unwrap();
        let second = issuer.component(1).unwrap();
        let foreign = sibling.component(0).unwrap();
        assert_eq!(issuer.component(2), Err(RowReadError::OutOfBounds));
        let mut source = pending(0, &[b"field"]);
        assert_eq!(
            issuer.push_component(&mut source, foreign, b""),
            Err(RowBufferError::WrongSchema)
        );
        assert_eq!(
            issuer.push_component(&mut source, second, b""),
            Err(RowBufferError::InvalidOrder)
        );
        issuer.push_component(&mut source, first, b"").unwrap();
        assert_eq!(issuer.finish(&mut source), Err(RowReadError::InvalidSchema));
        assert_eq!(
            source.try_push_payload(b"late"),
            Err(RowBufferError::InvalidOrder)
        );
        assert_eq!(
            issuer.push_component(&mut source, first, b""),
            Err(RowBufferError::InvalidOrder)
        );
        let mut arena = ModelRowArena::new();
        assert_eq!(
            arena.intern(source.try_row(schema).unwrap()),
            Err(ModelRowError::InvalidSchema)
        );
        issuer
            .push_component(&mut source, second, b"ordered")
            .unwrap();
        issuer.finish(&mut source).unwrap();
        let id = arena.intern(source.try_row(schema).unwrap()).unwrap();
        source.clear();
        let row = arena.row(id).unwrap();
        assert_eq!(row.component(foreign), Err(RowReadError::WrongSchema));
        assert_eq!(row.payload_at(0).unwrap(), b"field");
        assert_eq!(row.component(first).unwrap().bytes(), b"");
        let resolved = row.component(second).unwrap();
        assert_eq!(resolved.bytes(), b"ordered");
        arena
            .with_segment(resolved.location(), |bytes| assert_eq!(bytes, b"ordered"))
            .unwrap();
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn complete_values_are_shared_across_rows_but_not_schemas_or_collisions() {
        let (schema, issuer) = PayloadIssuer::try_new(1, 8).unwrap();
        let (foreign, second_issuer) = PayloadIssuer::try_new(1, 8).unwrap();
        let mut arena = ModelRowArena::with_hash(|_| 0);
        let mut first = pending(1, &[b"ab", b"cd", b"ab"]);
        issuer.finish(&mut first).unwrap();
        let source = first.try_row(schema).unwrap();
        let location = arena
            .intern_value(source.payload_value(0).unwrap())
            .unwrap();
        let id = arena.intern(source).unwrap();
        let mut copy = pending(2, &[b"ab"]);
        issuer.finish(&mut copy).unwrap();
        let other = arena.intern(copy.try_row(schema).unwrap()).unwrap();
        let mut copy = pending(2, &[b"ab"]);
        second_issuer.finish(&mut copy).unwrap();
        let different = arena.intern(copy.try_row(foreign).unwrap()).unwrap();
        assert_eq!(arena.values.entries.len(), 3);
        let row = arena.row(id).unwrap();
        assert_eq!(row.payload_locator(0).unwrap(), location);
        assert_eq!(row.payload_locator(2).unwrap(), location);
        assert_eq!(row.payload_at(1).unwrap(), b"cd");
        assert_eq!(
            arena.row(other).unwrap().payload_locator(0).unwrap(),
            location
        );
        assert_ne!(
            arena.row(different).unwrap().payload_locator(0).unwrap(),
            location
        );
        assert_eq!(
            arena.intern_value(ValueRef::Bool(true)),
            Err(ModelRowError::UnsupportedDomain)
        );
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn raw_relabelled_and_modified_payloads_cannot_be_published() {
        let (schema, issuer) = PayloadIssuer::try_new(1, 8).unwrap();
        let (other, _) = PayloadIssuer::try_new(1, 8).unwrap();
        let mut source = pending(0, &[b"abc"]);
        let mut arena = ModelRowArena::new();
        let raw = source.try_row(schema).unwrap();
        assert_eq!(raw.payload_value(0), Err(RowReadError::InvalidSchema));
        assert_eq!(arena.intern(raw), Err(ModelRowError::InvalidSchema));
        issuer.finish(&mut source).unwrap();
        let valid = source.try_row(schema).unwrap();
        let id = arena.intern(valid).unwrap();
        assert_eq!(
            valid.payload_value(0),
            arena.row(id).unwrap().payload_value(0)
        );
        assert_eq!(source.try_row(other), Err(RowReadError::WrongSchema));
        source.try_push_payload(b"extra").unwrap();
        assert_eq!(
            arena.intern(source.try_row(schema).unwrap()),
            Err(ModelRowError::InvalidSchema)
        );
        assert_eq!(arena.values.entries.len(), 1);
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn only_complete_arena_locations_reach_the_callback() {
        let (schema, issuer) = PayloadIssuer::try_new(1, 8).unwrap();
        let large = vec![42; ROW_SEGMENT_BYTES + 1];
        let mut source = pending(0, &[b"", b"abc", &large]);
        issuer.finish(&mut source).unwrap();
        let mut arena = ModelRowArena::new();
        let id = arena.intern(source.try_row(schema).unwrap()).unwrap();
        drop(source);
        let row = arena.row(id).unwrap();
        for ordinal in 0..3 {
            let location = row.payload_locator(ordinal).unwrap();
            arena
                .with_segment(location, |bytes| {
                    assert_eq!(bytes, row.payload_at(ordinal).unwrap());
                    assert_eq!(bytes.as_ptr(), row.payload_at(ordinal).unwrap().as_ptr());
                })
                .unwrap();
        }
        let location = row.payload_locator(1).unwrap();
        assert_eq!(
            ModelRowArena::new().with_segment(location, |_| unreachable!()),
            Err(ModelRowError::WrongOwner)
        );
        for invalid in [
            SegmentSlice {
                length: 1,
                ..location
            },
            SegmentSlice {
                offset: location.offset + 1,
                length: 2,
                ..location
            },
            SegmentSlice {
                length: u64::MAX,
                ..location
            },
            arena.rows[0].header,
        ] {
            assert_eq!(
                arena.with_segment(invalid, |_| unreachable!()),
                Err(ModelRowError::InvalidPath)
            );
        }
    }
}
