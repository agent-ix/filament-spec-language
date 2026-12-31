// SPDX-License-Identifier: AGPL-3.0-or-later
//! One bounded writer for contiguous and segmented canonical successor keys.

use super::{write_arena_using, Bounded, Error, ModelKeyError, Scope, Sink};
use crate::simulation::model::NativeCandidateId;
use crate::simulation::StateKeyError;
use fsl_eval_kernel::exact_key_index::{ExactKeyAccessError, ExactKeyFingerprint, ExactKeyView};
use fsl_foundation::diagnostic::EncodingRefusal;

const CHUNK: usize = 4096;

/// Canonical RFC 8785 output, owned in bounded fragments.
#[derive(Debug)]
pub struct NativeKeyProjection {
    candidate: NativeCandidateId,
    parts: Vec<Vec<u8>>,
}

impl NativeKeyProjection {
    /// Bind bytes from the canonical row writer to one producer occurrence.
    pub(in crate::simulation::model) fn from_canonical_bytes(
        candidate: NativeCandidateId,
        bytes: Vec<u8>,
    ) -> Self {
        Self {
            candidate,
            parts: vec![bytes],
        }
    }

    /// Occurrence whose successful projection authorizes adoption.
    pub const fn candidate(&self) -> NativeCandidateId {
        self.candidate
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

impl ExactKeyView for NativeKeyProjection {
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        for part in &self.parts {
            visitor(part)?;
        }
        Ok(())
    }

    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        self.parts.iter().try_fold(0_u64, |total, part| {
            total
                .checked_add(u64::try_from(part.len()).map_err(|_| ExactKeyAccessError::Read)?)
                .ok_or(ExactKeyAccessError::Read)
        })
    }
}

impl ExactKeyFingerprint for NativeKeyProjection {
    fn exact_key_fingerprint(&self) -> u64 {
        <Self as ExactKeyView>::exact_key_fingerprint(self).unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{IdentityLimits, StructuralSink};
    use super::*;
    use crate::simulation::model::key_budget::test_route;
    use crate::simulation::{NativeExpansionOrdinal, NativeParentOrdinal, NativeRowOrdinal};
    use filament_exact::{Cancel, CancelCause};
    use ix_trace_rs::trace;

    #[test]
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
        assert_eq!(key.exact_len().unwrap() as usize, expected.len());
        assert_eq!(
            ExactKeyFingerprint::exact_key_fingerprint(&key),
            fsl_eval_kernel::exact_key_index::exact_key_view_fingerprint(&expected).unwrap()
        );
        assert!(fsl_eval_kernel::exact_key_index::exact_key_views_equal(&key, &expected).unwrap());
        assert_eq!(ctx.builder().live(), 0);
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn segmented_projection_exact_view_distinguishes_changed_bytes() {
        let parts = vec![b"canonical-".to_vec(), b"key".to_vec()];
        let projection = NativeKeyProjection {
            candidate: NativeCandidateId {
                binding: 0,
                parent: crate::simulation::NativeParentOrdinal(0),
                ordinal: crate::simulation::NativeExpansionOrdinal(0),
                global_ordinal: crate::simulation::NativeRowOrdinal(0),
            },
            parts,
        };
        assert!(fsl_eval_kernel::exact_key_index::exact_key_views_equal(
            &projection,
            b"canonical-key".as_slice()
        )
        .unwrap());
        assert!(!fsl_eval_kernel::exact_key_index::exact_key_views_equal(
            &projection,
            b"canonical-kef".as_slice()
        )
        .unwrap());
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn one_slot_index_checks_exact_bytes_after_forced_projection_collision() {
        use fsl_eval_kernel::exact_key_index::{exact_key_views_equal, ExactKeyIndex};

        let mut index = ExactKeyIndex::dense(1).unwrap();
        let mut retained: Vec<Vec<u8>> = vec![b"first canonical projection".to_vec()];
        assert!(index
            .try_insert_by(
                retained[0].as_slice(),
                0,
                |handle| retained.get(handle),
                |stored, query| exact_key_views_equal(stored.as_slice(), query),
            )
            .unwrap());

        retained.push(b"different canonical projection".to_vec());
        assert!(index
            .try_insert_by(
                retained[1].as_slice(),
                1,
                |handle| retained.get(handle),
                |stored, query| exact_key_views_equal(stored.as_slice(), query),
            )
            .unwrap());
        assert_eq!(
            index
                .get_by(
                    b"first canonical projection".as_slice(),
                    |handle| retained.get(handle),
                    |stored, query| exact_key_views_equal(stored.as_slice(), query),
                )
                .unwrap(),
            Some(0)
        );
        assert_eq!(
            index
                .get_by(
                    b"different canonical projection".as_slice(),
                    |handle| retained.get(handle),
                    |stored, query| exact_key_views_equal(stored.as_slice(), query),
                )
                .unwrap(),
            Some(1)
        );
        assert_eq!(
            index
                .try_insert_by(
                    b"first canonical projection".as_slice(),
                    2,
                    |handle| retained.get(handle),
                    |stored, query| exact_key_views_equal(stored.as_slice(), query),
                )
                .unwrap(),
            false
        );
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
        self.scope.canonical_to(&mut fragments, true, |writer| {
            write_arena_using(self.scope, &self.nodes, root, writer, true)
        })?;
        if fragments.parts.is_empty() {
            return Err(ModelKeyError::Unsupported("empty canonical key"));
        }
        let projection = NativeKeyProjection {
            candidate,
            parts: fragments.parts,
        };
        Ok(if projection.parts.len() == 1 {
            NativePostKeyOutcome::Encoded(projection)
        } else {
            NativePostKeyOutcome::Projected(projection)
        })
    }
}
