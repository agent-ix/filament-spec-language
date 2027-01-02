// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind the canonical state key projection to the same prepared C3 relation.

use fsl_eval_kernel::model_rows::{ModelRowError, ModelRowId, SchemaRows};
use fsl_foundation::diagnostic::{CatalogCode, EncodingRefusal};
use fsl_foundation::native_execution_limits::{ResidentLease, ResidentUsage};
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
use ix_trace_rs::implements;

use super::super::{
    encode::bounded, ModelKeyError, NativeKeyProjection, RowExpansionFailure, RowKeyExpansionError,
    BROKEN,
};
use super::{stop, BorrowedRelation, EvalContext, ExpansionFailure, RowRef};

use filament_canonical::{Error, Sink};
use filament_semantic_value::model_transition::ModelTransition;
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

    /// Write the canonical key under an empty lease on the caller's native
    /// execution ledger. The caller owns admission for its output sink.
    /// The projection returns the lease to empty on success or refusal.
    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    pub fn write_funded_canonical_key<S: Sink + ?Sized>(
        &self,
        row: RowRef<'_>,
        ctx: &EvalContext<'_>,
        lease: &mut ResidentLease<'_>,
        output: &mut S,
    ) -> Result<(), RowKeyExpansionError> {
        self.write_funded_key_with_usage(row, ctx, lease, ResidentUsage::default(), output)
    }

    pub(super) fn write_funded_key_with_usage<S: Sink + ?Sized>(
        &self,
        row: RowRef<'_>,
        ctx: &EvalContext<'_>,
        lease: &mut ResidentLease<'_>,
        base: ResidentUsage,
        output: &mut S,
    ) -> Result<(), RowKeyExpansionError> {
        use std::cell::{Cell, RefCell};

        let held = Cell::new(base.merge_workspace_bytes);
        let refusal = RefCell::new(None);
        let result = {
            let reservation = RefCell::new(&mut *lease);
            bounded::write_funded_row_key(
                self.system,
                &self.layout,
                &self.canonical_key,
                row,
                ctx,
                &|bytes| {
                    let next = held.get().saturating_add(bytes as u128);
                    reservation
                        .borrow_mut()
                        .resize(ResidentUsage {
                            merge_workspace_bytes: next,
                            ..base
                        })
                        .map_err(|record| {
                            refusal.replace(Some(*record));
                            ModelKeyError::Unsupported("canonical row workspace")
                        })?;
                    held.set(next);
                    Ok(())
                },
                output,
            )
        };
        let released = lease.resize(base);
        if let Some(record) = refusal.into_inner() {
            return Err(ExpansionFailure::Stopped(record).into());
        }
        result?;
        Ok(released.map_err(|record| ExpansionFailure::Stopped(*record))?)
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

    /// Copy one range of canonical bytes into the cursor's fixed merge workspace.
    pub(super) fn write_canonical_key_fragment(
        &self,
        row: RowRef<'_>,
        ctx: &EvalContext<'_>,
        start: usize,
        bytes: &mut [u8],
        fund: &dyn Fn(usize) -> Result<(), ModelKeyError>,
    ) -> Result<usize, RowKeyExpansionError> {
        let mut output = KeyFragment {
            bytes,
            skip: start,
            written: 0,
        };
        bounded::write_funded_row_key(
            self.system,
            &self.layout,
            &self.canonical_key,
            row,
            ctx,
            fund,
            &mut output,
        )?;
        Ok(output.written)
    }

    /// Copy one range of a checked transition's canonical identity for ordering.
    pub(super) fn write_transition_key_fragment(
        &self,
        transition: &ModelTransition,
        ctx: &EvalContext<'_>,
        start: usize,
        bytes: &mut [u8],
        fund: &dyn Fn(usize) -> Result<(), ModelKeyError>,
    ) -> Result<usize, ModelKeyError> {
        let mut output = KeyFragment {
            bytes,
            skip: start,
            written: 0,
        };
        bounded::write_funded_transition_key(
            transition,
            self.system.identity_limits(),
            ctx,
            fund,
            &mut output,
        )?;
        Ok(output.written)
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

pub(super) struct Discard;

struct KeyFragment<'a> {
    bytes: &'a mut [u8],
    skip: usize,
    written: usize,
}

impl Sink for KeyFragment<'_> {
    fn write_bytes(&mut self, input: &[u8]) -> Result<(), Error> {
        let skip = self.skip.min(input.len());
        self.skip -= skip;
        let remaining = &input[skip..];
        let copied = remaining.len().min(self.bytes.len() - self.written);
        let end = self.written + copied;
        self.bytes[self.written..end].copy_from_slice(&remaining[..copied]);
        self.written = end;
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
    use crate::simulation::StateKey;
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;
    use std::hash::{DefaultHasher, Hash, Hasher};

    #[test]
    #[trace("FR-1070-AC-14", "FR-126-AC-32")]
    fn owned_state_key_reuses_its_canonical_buffer() {
        let bytes = b"{\"value\":1}".to_vec();
        let buffer = bytes.as_ptr();
        let owned = StateKey::from_owned_canonical_bytes(bytes);
        assert_eq!(owned.as_bytes().as_ptr(), buffer);
        let shared = StateKey::from_canonical_bytes(owned.as_bytes().to_vec());
        assert_eq!(owned, shared);
        let hash = |key: &StateKey| {
            let mut hasher = DefaultHasher::new();
            key.hash(&mut hasher);
            hasher.finish()
        };
        assert_eq!(hash(&owned), hash(&shared));
    }

    #[test]
    #[trace("FR-1070-AC-14", "FR-1097-AC-9")]
    fn fixed_key_fragment_preserves_offset_across_writes() {
        let mut bytes = [0; 4];
        let mut fragment = KeyFragment {
            bytes: &mut bytes,
            skip: 5,
            written: 0,
        };
        for chunk in [b"abc".as_slice(), b"de", b"f", b"ghij"] {
            fragment.write_bytes(chunk).expect("fixed fragment");
        }
        assert_eq!(fragment.written, 4);
        assert_eq!(&bytes, b"fghi");

        let mut fragment = KeyFragment {
            bytes: &mut bytes,
            skip: 5,
            written: 0,
        };
        fragment.write_bytes(b"123").expect("offset past key");
        assert_eq!(fragment.written, 0);
    }

    #[test]
    #[trace("FR-1070-AC-14", "FR-101-AC-1")]
    fn transition_key_fragments_match_shared_canonical_encoding() {
        let identity = super::super::super::identity_limits();
        let transition = ModelTransition::new(
            r#"{"node":"step","package":"test"}"#.to_owned(),
            Some(r#"{"id":"a","type":"Cell"}"#.to_owned()),
            vec![r#"[1,{"value":"λ"}]"#.to_owned()],
            filament_canonical::Limits::new(identity.input_bytes),
        )
        .expect("checked identity texts");
        let expected = crate::simulation::key::canonical_bytes(&transition, identity)
            .expect("canonical transition key");
        crate::simulation::test_route::with_ctx(|eval| {
            for start in (0..=expected.len()).step_by(7) {
                let mut bytes = [0; 7];
                let mut fragment = KeyFragment {
                    bytes: &mut bytes,
                    skip: start,
                    written: 0,
                };
                bounded::write_transition_key(&transition, identity, eval, &mut fragment)
                    .expect("bounded transition fragment");
                let end = (start + bytes.len()).min(expected.len());
                assert_eq!(&bytes[..end - start], &expected[start..end]);
            }
        });
    }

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
