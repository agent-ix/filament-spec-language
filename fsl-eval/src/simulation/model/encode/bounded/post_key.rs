// SPDX-License-Identifier: AGPL-3.0-or-later
//! One bounded writer for contiguous and segmented canonical successor keys.

use super::{
    write_arena_using, Bounded, Error, Limits, ModelKeyError, Provision, Scope, Sink, Writer,
};
use std::hash::{Hash, Hasher};

use crate::simulation::model::NativeCandidateId;
use crate::simulation::StateKeyError;
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;

const CHUNK: usize = 4096;

/// Canonical RFC 8785 output, owned in bounded fragments.
#[derive(Debug)]
pub struct NativeKeyProjection {
    candidate: NativeCandidateId,
    len: usize,
    parts: Vec<Vec<u8>>,
}

impl NativeKeyProjection {
    /// Occurrence whose successful projection authorizes adoption.
    pub const fn candidate(&self) -> NativeCandidateId {
        self.candidate
    }

    /// Total encoded key length.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether the canonical identity is empty.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Compare the complete encoded key with contiguous stored bytes without joining fragments.
    #[must_use]
    pub fn matches_bytes(&self, bytes: &[u8]) -> bool {
        if bytes.len() != self.len {
            return false;
        }
        let mut offset = 0usize;
        for part in &self.parts {
            let Some(end) = offset.checked_add(part.len()) else {
                return false;
            };
            if bytes.get(offset..end) != Some(part.as_slice()) {
                return false;
            }
            offset = end;
        }
        offset == self.len
    }

    /// Compare this encoded identity with contiguous canonical bytes without joining fragments.
    #[implements("FR-1097-AC-9", "FR-120-AC-4")]
    pub fn compare_bytes(&self, bytes: &[u8]) -> std::cmp::Ordering {
        for (left, right) in self.bytes().zip(bytes.iter().copied()) {
            match left.cmp(&right) {
                std::cmp::Ordering::Equal => {}
                ordering => return ordering,
            }
        }
        self.len.cmp(&bytes.len())
    }

    /// Compare two encoded identities lexicographically across fragment boundaries.
    #[implements("FR-1097-AC-9", "FR-120-AC-4")]
    pub fn compare(&self, other: &Self) -> std::cmp::Ordering {
        for (left, right) in self.bytes().zip(other.bytes()) {
            match left.cmp(&right) {
                std::cmp::Ordering::Equal => {}
                ordering => return ordering,
            }
        }
        self.len.cmp(&other.len)
    }

    /// Compare the resulting byte iterators lexicographically regardless of chunk boundaries.
    pub fn bytes(&self) -> impl Iterator<Item = u8> + '_ {
        self.parts.iter().flatten().copied()
    }

    /// Visit the canonical bytes in order without joining the fragments.
    pub fn chunks(&self) -> impl Iterator<Item = &[u8]> {
        self.parts.iter().map(Vec::as_slice)
    }
}

impl Hash for NativeKeyProjection {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.len.hash(state);
        for part in &self.parts {
            state.write(part);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{IdentityLimits, StructuralSink};
    use super::*;
    use crate::simulation::model::key_budget::test_route;
    use crate::simulation::{NativeExpansionOrdinal, NativeParentOrdinal, NativeRowOrdinal};
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval_kernel::state_key_index::StateKeyIndex;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-9", "FR-120-AC-4")]
    fn stored_session_segmented_key_outlives_writer_with_exact_jcs_order() {
        let cancel = Cancel::new();
        let bounds = test_route::bounds(cancel.clone());
        let ctx = test_route::context(&bounds, 1 << 24);
        let candidate = NativeCandidateId {
            binding: 1,
            parent: NativeParentOrdinal(3),
            ordinal: NativeExpansionOrdinal(4),
            global_ordinal: NativeRowOrdinal(5),
        };
        let (key, expected) = {
            let scope = Scope::admitted(IdentityLimits::default(), &ctx);
            let mut sink = Bounded::new(&scope);
            sink.begin_object().unwrap();
            sink.name("z").unwrap();
            sink.text(&"x\"雪".repeat(1800)).unwrap();
            sink.name("a").unwrap();
            sink.text("10").unwrap();
            sink.end_object().unwrap();
            let expected = sink.finish_bytes().unwrap();
            let NativePostKeyOutcome::Projected(key) = sink.finish_post_key(candidate).unwrap()
            else {
                panic!("a large identity must cross a fragment boundary")
            };
            assert!(key.chunks().count() >= 2);
            assert!(key.chunks().all(|part| part.len() <= CHUNK));
            cancel.cancel(CancelCause::Deadline);
            assert!(matches!(
                sink.finish_post_key(candidate),
                Err(ModelKeyError::Stopped(_))
            ));
            (key, expected)
        };
        assert!(key.bytes().eq(expected.iter().copied()));
        assert!(key.matches_bytes(&expected));
        assert!(!key.matches_bytes(b"different-key"));
        assert_eq!(key.compare_bytes(&expected), std::cmp::Ordering::Equal);
        assert_eq!(
            key.compare_bytes(b"different-key"),
            std::cmp::Ordering::Greater
        );
        let mut index = StateKeyIndex::default();
        assert!(index
            .try_insert_by(&expected, 0, |_, existing| existing == &expected)
            .unwrap());
        assert_eq!(
            index.get_by(&key, |_, candidate| candidate.matches_bytes(&expected)),
            Some(0)
        );

        let mut expected_hash = std::collections::hash_map::DefaultHasher::new();
        expected.hash(&mut expected_hash);
        let mut projected_hash = std::collections::hash_map::DefaultHasher::new();
        key.hash(&mut projected_hash);
        assert_eq!(projected_hash.finish(), expected_hash.finish());
        assert_eq!(ctx.builder().live(), 0);
    }
}

/// Key preparation never turns a failed occurrence into a missing edge.
#[derive(Debug)]
pub enum NativePostKeyOutcome {
    /// A complete single-chunk key.
    Encoded(NativeKeyProjection),
    /// A validated stream of canonical key fragments.
    Projected(NativeKeyProjection),
    /// The key is outside the admitted encoding domain or size.
    Refused(EncodingRefusal),
    /// Preserve the original stop or physical failure until settlement.
    DeferredStop(StateKeyError),
}

struct Fragments<'s, 'a> {
    scope: &'s Scope<'a>,
    parts: Vec<Vec<u8>>,
    len: usize,
}

impl Fragments<'_, '_> {
    fn append(&mut self, mut bytes: &[u8]) -> Result<(), ModelKeyError> {
        self.len = self
            .len
            .checked_add(bytes.len())
            .ok_or(ModelKeyError::SizeOverflow)?;
        self.scope.bytes(self.len)?;
        while !bytes.is_empty() {
            self.scope.poll()?;
            if self.parts.last().is_none_or(|part| part.len() == CHUNK) {
                self.parts
                    .try_reserve(1)
                    .map_err(|_| EncodingRefusal::Allocation {
                        requested: (self.parts.len() + 1)
                            .saturating_mul(std::mem::size_of::<Vec<u8>>()),
                    })?;
                self.parts.push(Vec::new());
            }
            let part = self.parts.last_mut().ok_or(ModelKeyError::SizeOverflow)?;
            let count = bytes.len().min(CHUNK - part.len());
            part.try_reserve(count)
                .map_err(|_| EncodingRefusal::Allocation {
                    requested: part.len() + count,
                })?;
            part.extend_from_slice(&bytes[..count]);
            bytes = &bytes[count..];
        }
        Ok(())
    }
}

impl Sink for Fragments<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.append(bytes).map_err(|error| self.scope.refuse(error))
    }
}

impl Bounded<'_, '_> {
    pub(super) fn finish_post_key(
        &self,
        candidate: NativeCandidateId,
    ) -> Result<NativePostKeyOutcome, ModelKeyError> {
        let root = self
            .root
            .ok_or(ModelKeyError::Unsupported("identity root"))?;
        let mut fragments = Fragments {
            scope: self.scope,
            parts: Vec::new(),
            len: 0,
        };
        let mut reservation = Provision(self.scope);
        let mut writer = Writer::in_order_with_reservation(
            &mut fragments,
            Limits::new(self.scope.identity.input_bytes),
            &mut reservation,
        );
        let result = write_arena_using(self.scope, &self.nodes, root, &mut writer, true)
            .and_then(|()| writer.finish().map(|_| ()));
        self.scope.encoding_result(result, true)?;
        if fragments.parts.is_empty() {
            return Err(ModelKeyError::Unsupported("empty canonical key"));
        }
        let projection = NativeKeyProjection {
            candidate,
            len: fragments.len,
            parts: fragments.parts,
        };
        Ok(if projection.parts.len() == 1 {
            NativePostKeyOutcome::Encoded(projection)
        } else {
            NativePostKeyOutcome::Projected(projection)
        })
    }
}
