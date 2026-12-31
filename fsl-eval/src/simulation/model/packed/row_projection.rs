// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare the canonical key of an owner-bound retained row with borrowed key chunks.

use filament_canonical::{Error, Sink};
use fsl_eval_kernel::model_rows::{ModelRowError, ModelRowId, SchemaRows};
use fsl_eval_kernel::row_view::RowRef;
use ix_trace_rs::implements;

use super::super::super::runtime_contract::RowLayout;
use super::super::{NativeKeyProjection, RowKeyExpansionError};
use super::PackedLayout;
use crate::context::EvalContext;

impl PackedLayout {
    /// Compare the canonical key of a retained row with the producer's key.
    ///
    /// The prepared model owner binds the query and supplies its reusable
    /// `write_key` with the original evaluation context. It must finish the
    /// complete key before returning success. The outer result reports row
    /// custody failures. The inner result preserves layout and key writer
    /// failures even if the keys have already differed.
    #[implements("FR-1097-AC-7")]
    pub(super) fn retained_key_matches(
        &self,
        rows: &impl SchemaRows,
        id: &ModelRowId,
        query: &NativeKeyProjection,
        ctx: &mut EvalContext<'_>,
        write_key: &mut impl FnMut(
            RowRef<'_>,
            &mut EvalContext<'_>,
            &mut dyn Sink,
        ) -> Result<(), RowKeyExpansionError>,
    ) -> Result<Result<bool, RowKeyExpansionError>, ModelRowError> {
        let schema = self.schema();
        if rows.schema() != schema {
            return Err(ModelRowError::WrongSchema);
        }
        rows.with_row_view(id, |row| {
            if row.schema() != schema {
                return Err(ModelRowError::WrongSchema);
            }
            let mut comparison = CanonicalKeyMatch::new(query.chunks());
            Ok(write_key(row, ctx, &mut comparison).map(|()| comparison.finish()))
        })?
    }
}

/// Consume canonical writer output against borrowed chunks of another key.
pub(super) struct CanonicalKeyMatch<'key, I> {
    chunks: I,
    remaining: &'key [u8],
    equal: bool,
}

impl<'key, I: Iterator<Item = &'key [u8]>> CanonicalKeyMatch<'key, I> {
    pub(super) fn new(chunks: I) -> Self {
        Self {
            chunks,
            remaining: &[],
            equal: true,
        }
    }

    pub(super) fn finish(mut self) -> bool {
        self.equal && self.remaining.is_empty() && self.chunks.all(<[u8]>::is_empty)
    }
}

impl<'key, I: Iterator<Item = &'key [u8]>> Sink for CanonicalKeyMatch<'key, I> {
    fn write_bytes(&mut self, mut bytes: &[u8]) -> Result<(), Error> {
        while self.equal && !bytes.is_empty() {
            if self.remaining.is_empty() {
                let Some(chunk) = self.chunks.find(|chunk| !chunk.is_empty()) else {
                    self.equal = false;
                    break;
                };
                self.remaining = chunk;
            }
            let length = bytes.len().min(self.remaining.len());
            let (actual, tail) = bytes.split_at(length);
            let (expected, remaining) = self.remaining.split_at(length);
            self.equal = actual == expected;
            bytes = tail;
            self.remaining = remaining;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_canonical::{Limits, Writer};
    use ix_trace_rs::trace;

    fn write_sample(sink: &mut impl Sink, limits: Limits) -> Result<(), Error> {
        let mut writer = Writer::new(sink, limits);
        writer.begin_array()?;
        writer.string("A雪")?;
        writer.bool(true)?;
        writer.end_array()?;
        writer.finish().map(|_| ())
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn canonical_key_equality_is_independent_of_fragment_boundaries() {
        let key = "[\"A雪\",true]".as_bytes();
        let mut comparison = CanonicalKeyMatch::new(
            [&key[..1], b"", &key[1..4], &key[4..7], &key[7..], b""].into_iter(),
        );
        write_sample(&mut comparison, Limits::new(64)).expect("the complete key is written");
        assert!(comparison.finish());
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn canonical_key_comparison_distinguishes_a_prefix_and_a_changed_key() {
        let same_length = "[\"B雪\",true]".as_bytes();
        assert_eq!(same_length.len(), "[\"A雪\",true]".len());
        let differing: [&[u8]; 3] = [
            "[\"A雪\",true".as_bytes(),
            "[\"A雪\",true] ".as_bytes(),
            same_length,
        ];
        for key in differing {
            let mut comparison = CanonicalKeyMatch::new([&key[..1], &key[1..]].into_iter());
            write_sample(&mut comparison, Limits::new(64)).expect("the complete key is written");
            assert!(!comparison.finish());
        }
    }

    #[test]
    #[trace("FR-1097-AC-7")]
    fn canonical_writer_refusal_survives_an_earlier_difference() {
        let mut comparison = CanonicalKeyMatch::new([b"{".as_slice()].into_iter());
        let result = write_sample(&mut comparison, Limits::new(2));
        assert!(!comparison.equal, "the bracket already differed");
        assert!(matches!(result, Err(Error::Limit(_))));
    }
}
