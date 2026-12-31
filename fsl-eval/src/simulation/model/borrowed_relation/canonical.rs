// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind the canonical state key projection to the same prepared C3 relation.

use filament_canonical::{Error, Sink};
use fsl_eval_kernel::model_rows::{ModelRowError, ModelRowId, SchemaRows};
use ix_trace_rs::implements;

use super::super::{
    encode::bounded, ModelKeyError, NativeCandidateId, NativeKeyProjection, RowExpansionFailure,
    RowKeyExpansionError, BROKEN,
};
use super::{stop, BorrowedRelation, EvalContext, ExpansionFailure, RowRef};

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

    /// Project one producer-issued occurrence from its complete canonical row
    /// using the relation's existing key writer.
    #[implements("FR-1097-AC-7", "FR-1097-AC-9", "FR-120-AC-4")]
    pub fn project_canonical_key(
        &self,
        candidate: NativeCandidateId,
        row: RowRef<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<NativeKeyProjection, RowKeyExpansionError> {
        let bytes =
            bounded::row_key_bytes(self.system, &self.layout, &self.canonical_key, row, ctx)?;
        Ok(NativeKeyProjection::from_canonical_bytes(candidate, bytes))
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
