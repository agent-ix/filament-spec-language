// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind the canonical state key projection to the same prepared C3 relation.

use fsl_eval_kernel::model_rows::{ModelRowError, ModelRowId, SchemaRows};
use ix_trace_rs::implements;

use super::super::{
    encode::bounded, ModelKeyError, NativeKeyProjection, RowExpansionFailure, RowKeyExpansionError,
    BROKEN,
};
use super::{stop, BorrowedRelation, EvalContext, ExpansionFailure, RowRef};

use fsl_eval_kernel::exact_key_index::{ExactKeyAccessError, ExactKeyView};
use filament_canonical::{Error, Sink};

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
        RowKeyExpansionError::Expansion(RowExpansionFailure::Expansion(failure)) => failure,
        RowKeyExpansionError::Expansion(RowExpansionFailure::Layout(error)) => error
            .stop
            .map(ExpansionFailure::from_stop)
            .unwrap_or_else(|| stop(BROKEN)),
        RowKeyExpansionError::Key(_) => stop(BROKEN),
    }
}

impl BorrowedRelation<'_, '_> {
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

impl Sink for Discard {
    fn write_bytes(&mut self, _: &[u8]) -> Result<(), Error> {
        Ok(())
    }
}
