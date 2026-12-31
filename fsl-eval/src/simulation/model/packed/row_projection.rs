// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepare checked key projection handles and compare borrowed canonical key chunks.

use std::ops::Range;
use std::sync::Arc;

use filament_canonical::{Error, Sink};
use filament_checked::key::DeclarationKey;
use filament_exact::NodeKey;
use fsl_eval_kernel::model_rows::{ModelRowError, ModelRowId, SchemaRows};
use fsl_eval_kernel::row_view::{RowField, RowObject, RowRef};
use fsl_semantics::model::state::StateField;
use ix_trace_rs::implements;

use super::super::super::runtime_contract::{RowLayout, RowLayoutError, RowLayoutErrorCode};
use super::super::{ExpansionFailure, ModelSystem, NativeKeyProjection, RowKeyExpansionError};
use super::PackedLayout;
use crate::context::EvalContext;

/// Canonical projection order and schema-bound handles prepared for one layout.
pub(in crate::simulation::model) struct PreparedRowKey {
    objects: Vec<PreparedSlot>,
    variants: Vec<PreparedVariant>,
    fields: Vec<RowField>,
}

struct PreparedSlot {
    handle: RowObject,
    variants: Range<usize>,
}

struct PreparedVariant {
    declaration: Arc<Vec<StateField>>,
    field_start: usize,
}

impl PreparedRowKey {
    #[implements("FR-1097-AC-7", "FR-1097-AC-9", "FR-120-AC-4")]
    pub(in crate::simulation::model) fn new(
        system: &ModelSystem<'_>,
        layout: &PackedLayout,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let broken = || super::super::walk::stop(super::super::BROKEN);
        let schema = &layout.schema;
        let variant_count = schema
            .populations
            .iter()
            .flat_map(|population| &population.objects)
            .try_fold(0usize, |sum, object| sum.checked_add(object.variants.len()))
            .ok_or_else(|| ExpansionFailure::allocation(usize::MAX))?;
        let total = schema
            .object_descriptors
            .len()
            .saturating_mul(size_of::<PreparedSlot>())
            .saturating_add(variant_count.saturating_mul(size_of::<PreparedVariant>()))
            .saturating_add(
                schema
                    .field_descriptors
                    .len()
                    .saturating_mul(size_of::<RowField>()),
            );
        let mut objects = Vec::new();
        let mut variants = Vec::new();
        let mut fields = Vec::new();
        objects
            .try_reserve_exact(schema.object_descriptors.len())
            .map_err(|_| ExpansionFailure::allocation(total))?;
        variants
            .try_reserve_exact(variant_count)
            .map_err(|_| ExpansionFailure::allocation(total))?;
        fields
            .try_reserve_exact(schema.field_descriptors.len())
            .map_err(|_| ExpansionFailure::allocation(total))?;
        for population in &schema.populations {
            for object in &population.objects {
                ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                let ordinal = u32::try_from(objects.len()).map_err(|_| broken())?;
                let handle = layout
                    .object(schema.row.object_id(ordinal))
                    .map_err(|_| broken())?;
                let first_variant = variants.len();
                for variant in &object.variants {
                    ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                    let declaration = system.fields.get(&variant.identity).ok_or_else(broken)?;
                    if declaration.len() != variant.fields.len() {
                        return Err(broken());
                    }
                    variants.push(PreparedVariant {
                        declaration: Arc::clone(declaration),
                        field_start: fields.len(),
                    });
                    for (field, packed) in declaration.iter().zip(&variant.fields) {
                        ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                        if field.key != packed.key || field.optional != packed.optional {
                            return Err(broken());
                        }
                        let ordinal = u32::try_from(fields.len()).map_err(|_| broken())?;
                        fields.push(
                            layout
                                .field(schema.row.field_id(ordinal))
                                .map_err(|_| broken())?,
                        );
                    }
                }
                objects.push(PreparedSlot {
                    handle,
                    variants: first_variant..variants.len(),
                });
            }
        }
        Ok(Self {
            objects,
            variants,
            fields,
        })
    }

    pub(in crate::simulation::model) fn populations<'a>(
        &'a self,
        layout: &'a PackedLayout,
    ) -> impl Iterator<Item = (&'a DeclarationKey, impl Iterator<Item = PreparedObject<'a>>)> + 'a
    {
        let mut object_index = 0;
        layout.schema.populations.iter().map(move |population| {
            let start = object_index;
            object_index += population.objects.len();
            let objects = population
                .objects
                .iter()
                .zip(&self.objects[start..object_index])
                .map(move |(object, slot)| PreparedObject {
                    key: &object.key,
                    handle: &slot.handle,
                    variants: &self.variants[slot.variants.clone()],
                    fields: &self.fields,
                });
            (&population.key, objects)
        })
    }
}

pub(in crate::simulation::model) struct PreparedObject<'a> {
    pub key: &'a str,
    pub handle: &'a RowObject,
    variants: &'a [PreparedVariant],
    fields: &'a [RowField],
}

impl<'a> PreparedObject<'a> {
    pub(in crate::simulation::model) fn fields(
        &self,
        variant: u32,
    ) -> Option<impl Iterator<Item = (&'a StateField, &'a RowField)> + 'a> {
        let variant = self.variants.get(usize::try_from(variant).ok()?)?;
        let fields = self
            .fields
            .get(variant.field_start..variant.field_start + variant.declaration.len())?;
        Some(variant.declaration.iter().zip(fields))
    }
}

impl PackedLayout {
    #[implements("FR-1097-AC-7")]
    pub(in crate::simulation::model) fn match_canonical_key(
        expected: &[u8],
        write: impl FnOnce(&mut dyn Sink) -> Result<(), RowKeyExpansionError>,
    ) -> Result<bool, RowKeyExpansionError> {
        let mut comparison = CanonicalKeyMatch::new(std::iter::once(expected));
        write(&mut comparison)?;
        Ok(comparison.finish())
    }

    pub(in crate::simulation::model) fn canonical_row_view<'a>(
        &self,
        row: RowRef<'a>,
    ) -> Result<RowRef<'a>, RowLayoutError> {
        if row.schema() != self.schema() {
            return Err(RowLayoutError::new(RowLayoutErrorCode::WrongSchema));
        }
        self.checked_loan(row)
    }

    pub(in crate::simulation::model) fn canonical_enum_family(
        &self,
        key: &NodeKey,
    ) -> Option<&[u8]> {
        self.enum_family_bytes(key)
    }

    /// Compare the canonical key of a retained row with the producer's key.
    ///
    /// The prepared model owner binds the query and supplies its reusable
    /// `write_key` with the original evaluation context. It must finish the
    /// complete key before returning success. The outer result reports row
    /// custody failures. The inner result preserves layout and key writer
    /// failures even if the keys have already differed.
    #[implements("FR-1097-AC-7")]
    pub(in crate::simulation::model) fn retained_key_matches(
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
