// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind the canonical state key projection to the same prepared C3 relation.

use fsl_eval_kernel::model_rows::{ModelRowError, ModelRowId, SchemaRows};
use fsl_foundation::diagnostic::{CatalogCode, EncodingRefusal};
use fsl_foundation::native_execution_limits::{NativeExecutionLimit, NativeExecutionLimitsV1};
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
use ix_trace_rs::implements;

use super::super::{
    encode::bounded, ModelKeyError, NativeKeyProjection, RowExpansionFailure, RowKeyExpansionError,
    BROKEN,
};
use super::{stop, BorrowedRelation, EvalContext, ExpansionFailure, RowRef};

use filament_canonical::{Error, Sink};
use fsl_eval_kernel::exact_key_index::{ExactKeyAccessError, ExactKeyView};

/// Segmented canonical row-key output from one prepared borrowed relation.
/// C2 can compare this view without joining it into a contiguous `Vec`.
#[derive(Debug)]
pub struct CanonicalKeyProjection {
    relation: crate::simulation::runtime_contract::BorrowedRelationKey,
    chunks: Vec<Vec<u8>>,
    length: u64,
}

impl CanonicalKeyProjection {
    /// Visit canonical bytes in order without joining the projection chunks.
    pub fn bytes(&self) -> impl Iterator<Item = u8> + '_ {
        self.chunks.iter().flatten().copied()
    }

    /// Whether this projection was written by the named prepared relation.
    pub fn belongs_to(
        &self,
        relation: crate::simulation::runtime_contract::BorrowedRelationKey,
    ) -> bool {
        self.relation == relation
    }

    /// Fallibly assemble canonical bytes for retention after an exact miss.
    pub fn try_to_vec(&self) -> Result<Vec<u8>, RowKeyExpansionError> {
        let capacity = usize::try_from(self.length).map_err(|_| ModelKeyError::SizeOverflow)?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(capacity).map_err(|_| {
            ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: capacity,
            })
        })?;
        for chunk in &self.chunks {
            bytes.extend_from_slice(chunk);
        }
        Ok(bytes)
    }
}

impl ExactKeyView for CanonicalKeyProjection {
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        for chunk in &self.chunks {
            visitor(chunk)?;
        }
        Ok(())
    }

    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        Ok(self.length)
    }
}

pub(super) fn expansion_failure(error: RowKeyExpansionError) -> ExpansionFailure {
    match error {
        RowKeyExpansionError::Key(ModelKeyError::Stopped(record)) => {
            ExpansionFailure::Stopped(record)
        }
        RowKeyExpansionError::Key(ModelKeyError::Encoding(EncodingRefusal::Allocation {
            requested,
        })) => ExpansionFailure::allocation(requested),
        RowKeyExpansionError::Key(ModelKeyError::Encoding(EncodingRefusal::Limit(limit))) => {
            let amount = u64::try_from(limit.actual())
                .map(filament_exact::Needed::Exact)
                .unwrap_or(filament_exact::Needed::AtLeast(u64::MAX));
            ExpansionFailure::Stopped(
                StopRecord::limit(
                    StopCause::InputLimit,
                    limit.setting().name(),
                    limit.configured_bound(),
                    StopNeeded {
                        amount,
                        unit: StopUnit::Bytes,
                    },
                )
                .expect("canonical input-byte bounds always name their setting"),
            )
        }
        RowKeyExpansionError::Key(ModelKeyError::Encoding(EncodingRefusal::NoEncoding(_))) => {
            ExpansionFailure::fault(CatalogCode::new("invalid_runtime_input", "invalid-value"))
        }
        RowKeyExpansionError::Expansion(RowExpansionFailure::Expansion(failure)) => failure,
        RowKeyExpansionError::Expansion(RowExpansionFailure::Layout(error)) => error
            .stop
            .map(ExpansionFailure::from_stop)
            .unwrap_or_else(|| stop(BROKEN)),
        RowKeyExpansionError::Key(_) => stop(BROKEN),
    }
}

impl BorrowedRelation<'_, '_> {
    pub(super) fn candidate_key_bytes(
        &self,
        row: RowRef<'_>,
        live_row_bytes: u128,
        limits: NativeExecutionLimitsV1,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<u8>, ExpansionFailure> {
        let mut key = CandidateKey {
            bytes: Vec::new(),
            live_row_bytes,
            limits,
            refusal: None,
        };
        let encoded = self.write_canonical_key(row, ctx, &mut key);
        if let Some(stop) = key.refusal {
            return Err(ExpansionFailure::Stopped(*stop));
        }
        encoded.map_err(expansion_failure)?;
        Ok(key.bytes)
    }

    /// Write the full semantic key of an admitted root or successor.
    ///
    /// The requesting evaluation context supplies the original bounds and
    /// cancellation. The sink can compare the output without retaining bytes.
    #[implements("FR-1097-AC-7", "FR-1097-AC-9", "FR-120-AC-4")]
    pub fn write_canonical_key<S: Sink + ?Sized>(
        &self,
        row: RowRef<'_>,
        ctx: &mut EvalContext<'_>,
        output: &mut S,
    ) -> Result<(), RowKeyExpansionError> {
        bounded::write_row_key(
            self.system,
            &self.layout,
            &self.canonical_key,
            row,
            ctx,
            output,
        )
    }

    /// Obtain the complete canonical key for a selected state.
    #[implements("FR-1097-AC-7", "FR-1097-AC-9", "FR-120-AC-4")]
    pub fn canonical_key_bytes(
        &self,
        row: RowRef<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, RowKeyExpansionError> {
        bounded::row_key_bytes(self.system, &self.layout, &self.canonical_key, row, ctx)
    }

    /// Project a producer row into a segmented exact-key view for C2 lookup.
    /// The same canonical writer supplies every byte; no contiguous key is
    /// assembled until the exact store reports a miss.
    pub fn project_canonical_key(
        &self,
        row: RowRef<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CanonicalKeyProjection, RowKeyExpansionError> {
        let chunks =
            bounded::row_key_fragments(self.system, &self.layout, &self.canonical_key, row, ctx)?;
        let length = chunks.iter().try_fold(0u64, |length, chunk| {
            length
                .checked_add(u64::try_from(chunk.len()).map_err(|_| ModelKeyError::SizeOverflow)?)
                .ok_or(ModelKeyError::SizeOverflow)
        })?;
        Ok(CanonicalKeyProjection {
            relation: self.discovery_key(),
            chunks,
            length,
        })
    }

    /// Compare a retained row through the same bound canonical writer.
    ///
    /// The outer result preserves C1 store custody errors. The inner result
    /// reports projection errors independently of equality.
    #[implements("FR-1097-AC-7")]
    pub fn retained_key_matches(
        &self,
        rows: &impl SchemaRows,
        id: &ModelRowId,
        query: &NativeKeyProjection,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<bool, RowKeyExpansionError>, ModelRowError> {
        self.layout
            .retained_key_matches(rows, id, query, ctx, &mut |row, ctx, sink| {
                self.write_canonical_key(row, ctx, sink)
            })
    }

    /// Enforce canonical key bounds without retaining any output.
    #[implements("FR-1097-AC-7", "FR-1097-AC-9")]
    pub fn validate_canonical_key(
        &self,
        row: RowRef<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), RowKeyExpansionError> {
        self.write_canonical_key(row, ctx, &mut Discard)
    }
}

struct Discard;

struct CandidateKey {
    bytes: Vec<u8>,
    live_row_bytes: u128,
    limits: NativeExecutionLimitsV1,
    refusal: Option<Box<StopRecord>>,
}

impl Sink for CandidateKey {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let length = self
            .bytes
            .len()
            .checked_add(bytes.len())
            .ok_or(Error::Allocation {
                requested: usize::MAX,
            })?;
        if length <= self.bytes.capacity() {
            self.bytes.extend_from_slice(bytes);
            return Ok(());
        }
        if let Err(stop) = self.limits.admit(
            NativeExecutionLimit::CandidateTileBytes,
            self.live_row_bytes + length as u128,
        ) {
            self.refusal = Some(stop);
            return Err(Error::ReservationDenied {
                requested: bytes.len(),
            });
        }
        let available = u128::from(self.limits.candidate_tile_bytes) - self.live_row_bytes;
        let capacity = self
            .bytes
            .capacity()
            .saturating_mul(2)
            .max(16)
            .min(usize::try_from(available).unwrap_or(usize::MAX))
            .max(length);
        self.bytes
            .try_reserve_exact(capacity - self.bytes.len())
            .map_err(|_| Error::Allocation {
                requested: capacity,
            })?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

impl Sink for Discard {
    fn write_bytes(&mut self, _: &[u8]) -> Result<(), Error> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-101-AC-11", "FR-1097-AC-9")]
    fn ordering_keys_preserve_input_bound_and_allocation() {
        let refused = LimitExceeded::new(Setting::IdentityInputBytes, 64, 65);
        let bound =
            expansion_failure(ModelKeyError::Encoding(EncodingRefusal::Limit(refused)).into());
        let ExpansionFailure::Stopped(record) = bound else {
            panic!("an identity byte bound is a typed input stop");
        };
        assert_eq!(record.cause, StopCause::InputLimit);
        assert_eq!(record.setting, Some(Setting::IdentityInputBytes.name()));
        assert_eq!(record.bound, Some(64));
        assert_eq!(
            record.needed,
            Some(StopNeeded {
                amount: filament_exact::Needed::Exact(65),
                unit: StopUnit::Bytes
            })
        );
        assert_eq!(
            expansion_failure(
                ModelKeyError::Encoding(EncodingRefusal::Allocation { requested: 128 }).into()
            ),
            ExpansionFailure::allocation(128)
        );
    }
}
