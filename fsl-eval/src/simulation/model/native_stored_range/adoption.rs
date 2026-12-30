// SPDX-License-Identifier: AGPL-3.0-or-later
//! Adopt only a successor lent by its original stored-parent page.

#[cfg(test)]
mod tests;

use super::{
    candidate_global_ordinal, origin_sidecar_allocation_bytes, ModelRowArena, ModelRowError,
    NativeCandidateOriginDeltaPage, NativeExpansionPageEvent, NativePackedRowError,
    NativeParentOrdinal, NativeStoredParentOriginCustody, NativeStoredParentRow,
    NativeStoredParentSessionPage,
};
use crate::simulation::model::{
    NativeExpansionCandidate, NativeExpansionCandidateDisposition, NativeTransitionKeyOutcome,
};
use crate::simulation::ExpansionFailure;
use filament_exact::{StorageBudget, StorageLease};
use ix_trace_rs::implements;
use std::sync::Arc;

/// Producer-issued identity unique to one bound session and candidate occurrence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeCandidateId {
    pub(in crate::simulation::model) binding: u64,
    /// Parent ordinal in the bound range.
    pub parent: NativeParentOrdinal,
    /// Local enumeration ordinal, including disabled occurrences.
    pub ordinal: super::NativeExpansionOrdinal,
    /// Original range-global ordinal before any selection or compaction.
    pub global_ordinal: super::NativeRowOrdinal,
}

/// A failed adoption never publishes a child to discovery.
#[derive(Debug)]
pub enum NativeAdoptionError {
    /// Candidate, parent, session, or delta does not belong to this page.
    Binding,
    /// The occurrence did not produce an admissible successor.
    NotSuccessor,
    /// Packed row shape or zero padding was invalid.
    Packed(NativePackedRowError),
    /// The row owner refused the handle or insertion.
    Row(ModelRowError),
    /// The retained child would exceed caller storage.
    Storage(ExpansionFailure),
}

fn validate_inactive_bits(
    layout: &super::NativeStateLayout,
    row: &[u8],
) -> Result<(), NativeAdoptionError> {
    use super::super::native_expansion::read_packed_bits;
    for (i, object) in layout.objects.iter().enumerate() {
        let end = layout
            .objects
            .get(i + 1)
            .map_or(layout.bit_len, |next| next.presence_bit);
        let mut start = object.variant_bit;
        if read_packed_bits(row, object.presence_bit, 1) == Some(1) {
            let index =
                read_packed_bits(row, object.variant_bit, usize::from(object.variant_width))
                    .and_then(|code| usize::try_from(code).ok())
                    .ok_or(NativeAdoptionError::Binding)?;
            let variant = object
                .variants
                .get(index)
                .ok_or(NativeAdoptionError::Binding)?;
            start = variant.fields.last().map_or(
                object.variant_bit + usize::from(object.variant_width),
                |field| field.bit_offset + usize::from(field.bit_width),
            );
        }
        if start > end {
            return Err(NativeAdoptionError::Binding);
        }
        while start < end {
            let width = (end - start).min(128);
            if read_packed_bits(row, start, width) != Some(0) {
                return Err(NativeAdoptionError::Packed(
                    NativePackedRowError::NonzeroPadding,
                ));
            }
            start += width;
        }
    }
    Ok(())
}

fn reserve(storage: &StorageBudget, bytes: usize) -> Result<StorageLease, NativeAdoptionError> {
    let size = u64::try_from(bytes)
        .map_err(|_| NativeAdoptionError::Storage(ExpansionFailure::allocation(bytes)))?;
    storage
        .reserve(size)
        .map_err(|stop| NativeAdoptionError::Storage(ExpansionFailure::from_stop(stop)))
}

impl NativeStoredParentSessionPage {
    fn candidate_id(&self, candidate: &NativeExpansionCandidate) -> NativeCandidateId {
        NativeCandidateId {
            binding: self.session_id,
            parent: self.parent,
            ordinal: candidate.ordinal,
            global_ordinal: candidate.global_ordinal,
        }
    }

    fn successor_bytes<'a>(
        &self,
        candidate: &'a NativeExpansionCandidate,
    ) -> Result<&'a [u8], NativeAdoptionError> {
        if self
            .model
            .as_ref()
            .is_none_or(|model| !Arc::ptr_eq(model, &candidate.model))
            || candidate.parent != self.parent
            || candidate.ordinal >= self.next_local_ordinal
            || candidate_global_ordinal(self.global_base, candidate.ordinal)
                != Some(candidate.global_ordinal)
            || !self
                .events
                .binary_search_by(|event| match event {
                    NativeExpansionPageEvent::Invariant(_) => std::cmp::Ordering::Less,
                    NativeExpansionPageEvent::Candidate(row) => row.ordinal.cmp(&candidate.ordinal),
                })
                .ok()
                .is_some_and(|index| {
                    matches!(&self.events[index],
                NativeExpansionPageEvent::Candidate(row) if std::ptr::eq(row, candidate))
                })
        {
            return Err(NativeAdoptionError::Binding);
        }
        if candidate.disposition != NativeExpansionCandidateDisposition::Successor
            || !matches!(
                candidate.transition_key,
                Some(NativeTransitionKeyOutcome::Encoded(_))
            )
        {
            return Err(NativeAdoptionError::NotSuccessor);
        }
        let bytes = candidate
            .post_state
            .as_deref()
            .ok_or(NativeAdoptionError::NotSuccessor)?;
        if bytes.len() != self.shape.logical_byte_len() {
            return Err(NativeAdoptionError::Packed(
                NativePackedRowError::LogicalLength {
                    expected: self.shape.logical_byte_len(),
                    actual: bytes.len(),
                },
            ));
        }
        let tail = candidate.model.layout.bit_len % 8;
        if candidate.model.layout.packed_row_shape().ok() != Some(self.shape)
            || (tail != 0 && bytes.last().is_some_and(|last| *last >> tail != 0))
        {
            return Err(NativeAdoptionError::Binding);
        }
        validate_inactive_bits(&candidate.model.layout, bytes)?;
        Ok(bytes)
    }

    /// Project the exact concrete RFC 8785 identity without restoring a model state.
    /// The producer owns shape validation and the original key failure category.
    #[implements("FR-1097-AC-9", "FR-120-AC-4")]
    pub fn post_key(
        &self,
        system: &super::ModelSystem<'_>,
        candidate: &NativeExpansionCandidate,
        ctx: &super::EvalContext<'_>,
    ) -> Result<super::super::NativePostKeyOutcome, NativeAdoptionError> {
        use super::super::{encode, NativePostKeyOutcome};
        use crate::simulation::StateKeyError;
        if !Arc::ptr_eq(&self.owner, &system.observation_owner) {
            return Err(NativeAdoptionError::Binding);
        }
        let bytes = self.successor_bytes(candidate)?;
        Ok(
            match encode::bounded::packed_model_bytes(
                system,
                &candidate.model.layout,
                bytes,
                self.candidate_id(candidate),
                ctx,
            ) {
                Ok(key) => key,
                Err(error) if error == encode::INVALID_PACKED_FIELD => {
                    return Err(NativeAdoptionError::Binding)
                }
                Err(error) => match encode::state_key_error(error, system.identity_limits()) {
                    StateKeyError::Encoding(refusal) => NativePostKeyOutcome::Refused(refusal),
                    stop => NativePostKeyOutcome::DeferredStop(stop),
                },
            },
        )
    }

    /// Intern one successful occurrence with its original origin custody.
    /// Pass the borrowed candidate from this page and its matching delta page.
    /// A no-write successor inherits both provenance roots. A write installs
    /// the resulting native indices, as in ModelSimState::reached_with_origins.
    #[implements("FR-1097-AC-9", "FR-226-AC-9")]
    pub fn adopt_successor(
        &self,
        candidate: &NativeExpansionCandidate,
        key: &super::super::NativeKeyProjection,
        origins: Option<&NativeCandidateOriginDeltaPage>,
        next: NativeParentOrdinal,
        arena: &ModelRowArena,
        storage: &StorageBudget,
    ) -> Result<NativeStoredParentRow, NativeAdoptionError> {
        let bytes = self.successor_bytes(candidate)?;
        if key.candidate() != self.candidate_id(candidate) {
            return Err(NativeAdoptionError::Binding);
        }
        let custody = match (&self.origin_custody, origins) {
            (None, None) => None,
            (Some(base), Some(page))
                if page.session_id == self.session_id
                    && page.page_index == self.page_index
                    && page.parent == self.parent
                    && base.parent == self.parent
                    && base.row == self.source_row
                    && Arc::ptr_eq(&base.owner, &self.owner) =>
            {
                let (indices, overlay) = if candidate.writes.is_empty() {
                    (&base.indices, base.overlay_lease.clone())
                } else {
                    let index = page
                        .deltas
                        .binary_search_by_key(&candidate.ordinal, |d| d.ordinal())
                        .map_err(|_| NativeAdoptionError::Binding)?;
                    let delta = &page.deltas[index];
                    if delta.parent() != candidate.parent
                        || delta.global_ordinal() != candidate.global_ordinal
                    {
                        return Err(NativeAdoptionError::Binding);
                    }
                    (delta.indices(), Some(delta.overlay_lease.clone()))
                };
                let lease = reserve(storage, origin_sidecar_allocation_bytes())?;
                Some((
                    indices.clone(),
                    base.writes.clone(),
                    base.root_lease.clone(),
                    overlay,
                    lease,
                ))
            }
            _ => return Err(NativeAdoptionError::Binding),
        };
        arena
            .with_row(&self.source_row, |_| ())
            .map_err(NativeAdoptionError::Row)?;
        let stride = self.shape.row_stride_bytes();
        let lease = reserve(storage, ModelRowArena::one_row_storage_bytes(stride))?;
        let mut padded = Vec::new();
        padded
            .try_reserve_exact(stride)
            .map_err(|_| NativeAdoptionError::Row(ModelRowError::Allocation))?;
        padded.extend_from_slice(bytes);
        padded.resize(stride, 0);
        self.shape
            .validate_padded_row(&padded)
            .map_err(NativeAdoptionError::Packed)?;
        let row = arena
            .intern_owned_leased(padded, lease)
            .map_err(NativeAdoptionError::Row)?;
        let origin_custody = custody
            .map(|(indices, writes, root_lease, overlay_lease, lease)| {
                triomphe::Arc::try_new(NativeStoredParentOriginCustody {
                    owner: self.owner.clone(),
                    root_lease,
                    overlay_lease,
                    parent: next,
                    row: row.clone(),
                    indices,
                    writes,
                    _lease: lease,
                })
                .map_err(|_| {
                    NativeAdoptionError::Storage(ExpansionFailure::allocation(
                        origin_sidecar_allocation_bytes(),
                    ))
                })
            })
            .transpose()?;
        Ok(NativeStoredParentRow {
            ordinal: next,
            row,
            origin_custody,
        })
    }
}
