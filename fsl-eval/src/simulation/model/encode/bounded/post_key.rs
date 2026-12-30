// SPDX-License-Identifier: AGPL-3.0-or-later
//! One bounded writer for contiguous and segmented canonical successor keys.

use super::{write_arena, Bounded, Error, Limits, ModelKeyError, Provision, Scope, Sink, Writer};
use crate::simulation::model::NativeCandidateId;
use crate::simulation::StateKeyError;
use filament_exact::StorageLease;
use fsl_foundation::diagnostic::EncodingRefusal;

const CHUNK: usize = 4096;

/// Canonical RFC 8785 output, retained under the caller's storage bound.
#[derive(Debug)]
pub struct NativeKeyProjection {
    candidate: NativeCandidateId,
    parts: Vec<Vec<u8>>,
    _lease: StorageLease,
}

impl NativeKeyProjection {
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
                self.scope.reserve(&mut self.parts, 1)?;
                self.parts.push(Vec::new());
            }
            let part = self.parts.last_mut().ok_or(ModelKeyError::SizeOverflow)?;
            let count = bytes.len().min(CHUNK - part.len());
            self.scope.reserve(part, count)?;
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
        let mut writer = Writer::with_reservation(
            &mut fragments,
            Limits::new(self.scope.identity.input_bytes),
            &mut reservation,
        );
        let result = write_arena(self.scope, &self.nodes, root, &mut writer)
            .and_then(|()| writer.finish().map(|_| ()));
        self.scope.encoding_result(result, false)?;
        let parts = fragments.parts;
        let retained = parts.iter().try_fold(
            parts
                .capacity()
                .saturating_mul(std::mem::size_of::<Vec<u8>>()),
            |sum, part| {
                sum.checked_add(part.capacity())
                    .ok_or(ModelKeyError::SizeOverflow)
            },
        )?;
        let projection = NativeKeyProjection {
            candidate,
            parts,
            _lease: self.scope.retain(retained)?,
        };
        Ok(if projection.parts.len() == 1 {
            NativePostKeyOutcome::Encoded(projection)
        } else {
            NativePostKeyOutcome::Projected(projection)
        })
    }
}
