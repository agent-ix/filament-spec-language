// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable, checked finite-model input for the native EN-1 transition
//! compiler. This IR contains no source text and is built only from admitted
//! model owners.

use filament_checked::key::DeclarationKey;
use filament_checked::node::{Arithmetic, IntegerDivisionOperator};
use filament_checked::{CheckedBody, NodeKind};
use filament_exact::{IeeeWidth, Integer, NodeKey, OrderingOperator, Value, ValueType, VariantId};
use filament_semantic_value::declaration::EqualityOperator;
use filament_semantic_value::location::ExpressionLocation;
use fsl_foundation::SourceCoordinates;
use ix_trace_rs::implements;
use std::sync::Arc;

mod checked_narrowing;
mod specialize;

/// One immutable object identity in the finite model universe.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct NativeObjectIdentity {
    /// The population declaration owning the identity.
    pub population: DeclarationKey,
    /// The canonical UTF-8 object key.
    pub key: Vec<u8>,
    /// The exact fixed universe identity used by reference values.
    pub universe: Option<filament_exact::UniverseId>,
}

/// A value-level object reference, which includes the admitted variant type
/// as well as the fixed object slot.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct NativeReferenceIdentity {
    /// Exact admitted `(universe, type, object)` reference identity.
    pub reference: filament_exact::ObjectReference,
}

/// The injective scalar domain of one packed field or operation parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeValueDomain {
    /// A Boolean field.
    Boolean,
    /// A binary64 value encoded by its complete bit pattern.
    Binary64,
    /// A bounded integer interval, inclusive at both ends.
    Integer {
        /// Inclusive lower endpoint.
        lower: String,
        /// Inclusive upper endpoint.
        upper: String,
        /// Exact lower endpoint used to materialize typed operation arguments.
        lower_value: Arc<Integer>,
        /// Exact upper endpoint used to authenticate integer literals.
        upper_value: Arc<Integer>,
    },
    /// A declaration-order finite enumeration.
    Enumeration {
        /// The enum declaration.
        declaration: NodeKey,
        /// Members in checked declaration order.
        variants: Vec<VariantId>,
        /// Whether declaration order defines ordering semantics.
        ordered: bool,
    },
    /// A reference into the fixed identity universe.
    Reference {
        /// Declared reference target, retained independently of populated
        /// identities so transition values can be reconstructed exactly.
        target: filament_exact::EffectiveId,
        /// Valid identities in canonical order.
        identities: Vec<NativeReferenceIdentity>,
    },
    /// A recursively optional value. `depth` is at most 16.
    Optional {
        /// The inner finite domain.
        inner: Box<Self>,
        /// Nesting depth including this option.
        depth: u8,
    },
}

/// Native-neutral refusal category emitted by checked IR export.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeIrUnsupported {
    /// The checked value has no finite identity domain.
    RequiresExplicitBound,
    /// Binary32 is outside the fixed-width profile.
    Binary32,
    /// Rational numbers are outside the scalar expression grammar.
    Rational,
    /// Text and byte strings are outside the finite identity profile.
    Text,
    /// Composite, record or union values are outside the scalar profile.
    CompositeValue,
    /// Sequences are outside the finite scalar profile.
    Sequence,
    /// Sets are outside the finite scalar profile.
    Set,
    /// Maps are outside the finite scalar profile.
    Map,
    /// A relationship has dynamic extent.
    RelationshipExtent,
    /// Dynamic function or operation calls are outside the expression grammar.
    DynamicCall,
    /// Operation result values are outside the transition profile.
    OperationResult,
    /// Random or probabilistic operation effects are outside the profile.
    ProbabilisticEffect,
    /// A value type lies outside the named profile categories.
    ValueShape,
    /// An expression node lies outside the scalar grammar.
    Expression,
    /// A selected operation has an unsupported effect or result.
    Operation,
    /// A state constraint clause is outside the safety/reachability profile.
    ConstraintClause,
    /// An operation frame exceeds the fixed identity universe.
    Frame,
    /// The operation has no writes, creations or deletions to lower.
    NoActionFrame,
}

/// A finite-domain refusal or an owner-bounded export stop.
pub(crate) enum NativeDomainFailure<E> {
    /// A checked scalar shape is outside the published profile.
    Unsupported(NativeIrUnsupported),
    /// Decimal rendering or another retained-model operation stopped.
    Export(NativeIrExportError<E>),
}

/// Generic export error, independent of the engine's typed budget/error API.
#[derive(Debug)]
pub enum NativeIrExportError<E> {
    /// The caller's work meter denied a checked-node visit.
    Meter(E),
    /// Existing model admission or packed-layout preparation stopped.
    Model(crate::simulation::ExpansionFailure),
    /// The checked model's original identity/reference admission failed.
    Admission(fsl_semantics::model::observation::AdmissionFailure),
    /// The smallest checked occurrence outside the published profile.
    Unsupported {
        /// Stable native-neutral refusal family.
        kind: NativeIrUnsupported,
        /// Source-authenticated checked locus.
        locus: NativeSourceLocus,
    },
    /// Checked arithmetic could not represent a finite packed layout.
    UnrepresentableLayout,
}

impl<E> From<crate::simulation::ExpansionFailure> for NativeIrExportError<E> {
    fn from(failure: crate::simulation::ExpansionFailure) -> Self {
        Self::Model(failure)
    }
}

/// Failure while metering or allocating the shared format-v1 packed view.
#[derive(Debug)]
pub enum NativePackedLayoutProjectionError<E> {
    /// The caller's work or retained-byte meter stopped before allocation.
    Meter(E),
    /// The conservative output-size bound overflowed.
    SizeOverflow,
    /// A projection allocation failed.
    Allocation,
    /// The source layout could not form a valid packed descriptor.
    Layout(NativePackedLayoutViewError),
}

/// A fixed object layout. Presence and variant are state bits; `identity` is
/// constant across the whole exploration and is never inferred from them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeObjectLayout {
    /// Fixed identity of this object slot.
    pub identity: NativeObjectIdentity,
    /// Admitted variants in declaration order.
    pub variants: Vec<NativeVariantLayout>,
    /// Bit offset of the runtime presence bit.
    pub presence_bit: usize,
    /// Bit offset of the runtime variant tag.
    pub variant_bit: usize,
    /// Width of the runtime variant tag.
    pub variant_width: u8,
}

impl NativeObjectLayout {
    /// Match an admitted reference to this slot using the reference's own
    /// effective variant and retained checked universe identity.
    #[must_use]
    pub fn contains_reference(&self, reference: &NativeReferenceIdentity) -> bool {
        self.identity.key == reference.reference.object().as_str().as_bytes()
            && self
                .identity
                .universe
                .as_ref()
                .is_some_and(|universe| universe == reference.reference.universe())
            && self.variants.iter().any(|variant| {
                variant.effective.as_ref() == Some(reference.reference.object_type())
            })
    }
}

/// One variant's packed field region.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeVariantLayout {
    /// Checked variant declaration.
    pub declaration: DeclarationKey,
    /// Effective runtime type identity for reference dispatch.
    pub effective: Option<filament_exact::EffectiveId>,
    /// Checked object declarations this variant conforms to, in canonical
    /// declaration-key order. Frame type selectors consume this table.
    pub conforms_to: Vec<DeclarationKey>,
    /// Fields in checked effective-attribute order.
    pub fields: Vec<NativeFieldLayout>,
}

/// One field's packed bit range and finite domain.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeFieldLayout {
    /// Stable field slot shared by every object variant that carries this
    /// effective field identity.
    pub index: u32,
    /// Effective declaring object type of the field.
    pub owner: Option<filament_exact::EffectiveId>,
    /// Checked field declaration.
    pub declaration: DeclarationKey,
    /// Source-visible field name, for diagnostics only.
    pub name: String,
    /// Field's injective finite domain.
    pub domain: NativeValueDomain,
    /// Whether the field may be absent.
    pub optional: bool,
    /// Bit offset in the complete packed state.
    pub bit_offset: usize,
    /// Bit width in the complete packed state.
    pub bit_width: u8,
}

/// Complete fixed identity universe and packed state width.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeStateLayout {
    /// Populations and identities in canonical declaration/key order.
    pub objects: Vec<NativeObjectLayout>,
    /// Every checked object-reference value in canonical packed order.
    pub references: Vec<NativeReferenceIdentity>,
    /// Exact packed width in bits.
    pub bit_len: usize,
}

/// Byte order for the stable packed-state interchange contract.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativePackedByteOrder {
    /// Byte 0 carries packed bits 0 through 7.
    LittleEndian,
}

/// Bit order within each packed byte.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativePackedBitOrder {
    /// The least-significant bit of byte 0 is packed bit 0.
    LeastSignificantBitFirst,
}

/// Order of fixed-width words over the canonical packed byte stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativePackedWordOrder {
    /// Word 0 contains bits 0 through 63; later words contain increasing ranges.
    LeastSignificantChunkFirst,
}

/// Stable order used when emitting a checked finite model's successors.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeSuccessorIdentityOrder {
    /// Operations are ordered by declaring type identity, then name bytes.
    pub operations: NativeOperationIdentityOrder,
    /// Receiver rows follow ascending `(population declaration, object key)`.
    pub receivers: NativeReceiverIdentityOrder,
    /// Arguments follow parameter declaration order; the final parameter
    /// dimension varies fastest.
    pub parameters: NativeParameterIdentityOrder,
    /// Frame and finite field-choice dimensions follow checked frame order;
    /// the final dimension varies fastest.
    pub frame_candidates: NativeFrameCandidateIdentityOrder,
    /// Equal transition identities emitted by distinct frame candidates are
    /// preserved in the expansion stream.
    pub duplicates: NativeSuccessorDuplicatePolicy,
}

/// Operation declaration ordering in a native successor stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeOperationIdentityOrder {
    /// Declaring type identity first, operation name bytes second.
    DeclaringTypeThenNameBytes,
}

/// Receiver identity ordering in a native successor stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeReceiverIdentityOrder {
    /// Ascending canonical object row identity: population declaration, key.
    PopulationThenObjectKey,
}

/// Parameter ordering in a native successor stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeParameterIdentityOrder {
    /// Declared parameter order, with the last finite dimension varying fastest.
    DeclarationOrderLastFastest,
}

/// Frame candidate ordering in a native successor stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeFrameCandidateIdentityOrder {
    /// Membership selections in frame order, then final-state fields in row
    /// order; the final dimension varies fastest.
    FrameMembershipThenFinalStateFieldsLastFastest,
}

/// Duplicate successor policy in a native expansion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeSuccessorDuplicatePolicy {
    /// Preserve every emitted candidate, even when transition identities match.
    PreserveOccurrences,
}

/// Stable checked packed-state view shared by native consumers.
///
/// This is a descriptor over the one `NativeStateLayout` owned by
/// `fsl-eval::simulation`. CPU and GPU providers consume the same identity,
/// offset, finite-code, and ordering contract; this view does not define a
/// second packer. Providers emit successors under this contract; request
/// admission, worker scheduling, accounting, retention, settlement and
/// counterexample replay remain owned by EN-1.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativePackedLayoutView {
    /// Version of this stable packed-layout view.
    pub format_version: u16,
    /// Exact state bit count, excluding no padding at the end.
    pub bit_len: usize,
    /// Number of logical bytes carrying bits in the state.
    pub logical_byte_len: usize,
    /// Physical row stride in bytes, rounded up to complete 64-bit words.
    pub row_stride_bytes: usize,
    /// Packed byte order.
    pub byte_order: NativePackedByteOrder,
    /// Bit order within each packed byte.
    pub bit_order: NativePackedBitOrder,
    /// Logical word width used by consumers for chunked execution.
    pub word_width_bits: u8,
    /// Word order over the canonical byte stream.
    pub word_order: NativePackedWordOrder,
    /// Number of logical words needed to cover `bit_len`.
    pub word_count: usize,
    /// Zero padding bits in the final logical word.
    pub trailing_word_padding_bits: u8,
    /// Zero padding bits in the final logical byte, if the state is not byte-aligned.
    pub trailing_byte_padding_bits: u8,
    /// Zero padding bytes between the logical bytes and the next row stride.
    pub trailing_row_padding_bytes: usize,
    /// Object records, not whole-state words, in canonical `(population, key)` order.
    pub objects: Vec<NativePackedObjectRow>,
    /// Admitted reference codes in canonical identity order.
    pub references: Vec<NativeReferenceIdentity>,
    /// Successor identity and enumeration order shared by backends.
    pub successor_order: NativeSuccessorIdentityOrder,
}

/// A packed state row did not match its logical or padded ABI length.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativePackedRowError {
    /// The descriptor's logical length exceeds its declared row stride.
    InvalidLayout,
    /// Logical state bytes did not have the exact byte length declared by the view.
    LogicalLength {
        /// Number of logical bytes declared by the descriptor.
        expected: usize,
        /// Number of logical bytes in the supplied row.
        actual: usize,
    },
    /// Padded state bytes did not have the exact row stride declared by the view.
    RowStrideLength {
        /// Padded byte stride declared by the descriptor.
        expected: usize,
        /// Padded byte length of the supplied row.
        actual: usize,
    },
    /// A padding bit or byte was nonzero.
    NonzeroPadding,
}

/// A finite packed owner value could not fit the shared format-v1 identity fields.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativePackedLayoutViewError {
    /// A field in the packed owner is outside the native v1 profile.
    UnsupportedOwnerField,
    /// Allocation of the packed owner projection failed.
    OwnerAllocation,
    /// The public descriptor has inconsistent or unrepresentable row dimensions.
    InvalidDimensions,
    /// Too many distinct fields for a stable `u32` field slot.
    FieldIndexOutOfRange,
    /// One packed field width cannot fit the stable v1 width field.
    FieldWidthOutOfRange,
    /// The packed owner disagrees with the evaluator's checked layout.
    OwnerMismatch,
}

impl NativePackedLayoutView {
    /// Project the authoritative current packed owner into format v1.
    #[implements("FR-101-AC-21")]
    pub fn from_packed_owner(
        owner: &super::packed::PackedLayoutView,
        checked_layout: &NativeStateLayout,
    ) -> Result<Self, NativePackedLayoutViewError> {
        let dimensions = packed_row_dimensions(owner.bit_len)?;
        if owner.byte_len != dimensions.logical_byte_len
            || owner.word_width_bits != 64
            || owner.word_count != dimensions.word_count
            || owner.byte_order != super::packed::PackedByteOrder::LittleEndian
            || owner.bit_order != super::packed::PackedBitOrder::LeastSignificantBitFirst
            || owner.word_order != super::packed::PackedWordOrder::LeastSignificantChunkFirst
            || owner.partial_word_padding != super::packed::PackedPadding::Zero
        {
            return Err(NativePackedLayoutViewError::InvalidDimensions);
        }
        let mut fields = Vec::<(DeclarationKey, u32)>::new();
        let mut references = Vec::new();
        let mut objects = Vec::new();
        objects
            .try_reserve_exact(owner.objects.len())
            .map_err(|_| NativePackedLayoutViewError::OwnerAllocation)?;
        for object in &owner.objects {
            let mut variants = Vec::new();
            variants
                .try_reserve_exact(object.variants.len())
                .map_err(|_| NativePackedLayoutViewError::OwnerAllocation)?;
            for variant in &object.variants {
                let mut codes = Vec::new();
                codes
                    .try_reserve_exact(variant.fields.len())
                    .map_err(|_| NativePackedLayoutViewError::OwnerAllocation)?;
                for field in &variant.fields {
                    let index = if let Some((_, index)) = fields
                        .iter()
                        .find(|(identity, _)| identity == &field.identity)
                    {
                        *index
                    } else {
                        let next = u32::try_from(fields.len())
                            .map_err(|_| NativePackedLayoutViewError::FieldIndexOutOfRange)?;
                        fields
                            .try_reserve(1)
                            .map_err(|_| NativePackedLayoutViewError::OwnerAllocation)?;
                        fields.push((try_declaration_key(&field.identity)?, next));
                        next
                    };
                    let bit_width = u8::try_from(field.bit_width)
                        .map_err(|_| NativePackedLayoutViewError::FieldWidthOutOfRange)?;
                    let value_bit_width = field
                        .bit_width
                        .checked_sub(usize::from(field.optional))
                        .ok_or(NativePackedLayoutViewError::InvalidDimensions)?;
                    let value_bit_width = u8::try_from(value_bit_width)
                        .map_err(|_| NativePackedLayoutViewError::FieldWidthOutOfRange)?;
                    let value_bit_offset = field
                        .bit_offset
                        .checked_add(usize::from(field.optional))
                        .ok_or(NativePackedLayoutViewError::InvalidDimensions)?;
                    codes.push(NativePackedFieldCode {
                        index,
                        declaration: try_declaration_key(&field.identity)?,
                        bit_offset: field.bit_offset,
                        bit_width,
                        value_bit_offset,
                        value_bit_width,
                        optional: field.optional,
                        finite_code: native_finite_code(&field.code, &mut references)?,
                    });
                }
                variants.push(NativePackedVariantRow {
                    declaration: try_declaration_key(&variant.identity)?,
                    fields: codes,
                });
            }
            objects.push(NativePackedObjectRow {
                identity: NativeObjectIdentity {
                    population: try_declaration_key(&object.population)?,
                    key: try_copy_vec(object.key.as_bytes())?,
                    // `(population, key)` is the packed row identity. The
                    // packed owner does not retain a per-row UniverseId.
                    universe: None,
                },
                presence_bit_offset: object.presence_bit_offset,
                variant_tag_bit_offset: object.type_tag_bit_offset,
                variant_tag_bit_width: object.type_tag_width,
                variants,
            });
        }
        references.sort_unstable();
        references.dedup();
        let mut view = packed_view_from_owner(owner, objects, references)?;
        let checked = checked_layout.packed_view()?;
        let object_shapes_match = view.objects.len() == checked.objects.len()
            && view
                .objects
                .iter()
                .zip(&checked.objects)
                .all(|(owner_row, checked_row)| {
                    owner_row.identity.population == checked_row.identity.population
                        && owner_row.identity.key == checked_row.identity.key
                        && owner_row.presence_bit_offset == checked_row.presence_bit_offset
                        && owner_row.variant_tag_bit_offset == checked_row.variant_tag_bit_offset
                        && owner_row.variant_tag_bit_width == checked_row.variant_tag_bit_width
                        && owner_row.variants == checked_row.variants
                });
        if view.bit_len != checked.bit_len
            || view.logical_byte_len != checked.logical_byte_len
            || view.row_stride_bytes != checked.row_stride_bytes
            || view.word_count != checked.word_count
            || !object_shapes_match
            || view.references != checked.references
            || view.successor_order != checked.successor_order
        {
            return Err(NativePackedLayoutViewError::OwnerMismatch);
        }
        // The packed owner deliberately represents fixed row identity by
        // `(population, key)`. Universe identity comes from the checked model
        // projection and is restored only after the owner shape has matched.
        for (owner_row, checked_row) in view.objects.iter_mut().zip(&checked.objects) {
            owner_row.identity = try_object_identity(&checked_row.identity)?;
        }
        view.references = checked.references;
        Ok(view)
    }
    fn has_valid_row_dimensions(&self) -> bool {
        let Ok(dimensions) = packed_row_dimensions(self.bit_len) else {
            return false;
        };
        self.format_version == 1
            && self.byte_order == NativePackedByteOrder::LittleEndian
            && self.bit_order == NativePackedBitOrder::LeastSignificantBitFirst
            && self.word_width_bits == 64
            && self.word_order == NativePackedWordOrder::LeastSignificantChunkFirst
            && self.logical_byte_len == dimensions.logical_byte_len
            && self.word_count == dimensions.word_count
            && self.row_stride_bytes == dimensions.row_stride_bytes
            && self.trailing_word_padding_bits == dimensions.trailing_word_padding_bits
            && self.trailing_byte_padding_bits == dimensions.trailing_byte_padding_bits
            && self.trailing_row_padding_bytes == dimensions.trailing_row_padding_bytes
    }

    /// Copy one logical state row into its zero-padded fixed ABI stride.
    ///
    /// This performs only ABI padding; finite-value encoding remains owned by
    /// `NativeStateLayout` and its single CPU packer.
    pub fn pad_logical_row(&self, logical: &[u8]) -> Result<Vec<u8>, NativePackedRowError> {
        self.validate_logical_row(logical)?;
        let mut padded = vec![0; self.row_stride_bytes];
        padded[..logical.len()].copy_from_slice(logical);
        Ok(padded)
    }

    /// Validate one packed owner's logical byte row and its final-byte
    /// padding without allocating the padded row stride.
    pub fn validate_logical_row(&self, logical: &[u8]) -> Result<(), NativePackedRowError> {
        if !self.has_valid_row_dimensions() {
            return Err(NativePackedRowError::InvalidLayout);
        }
        if logical.len() != self.logical_byte_len {
            return Err(NativePackedRowError::LogicalLength {
                expected: self.logical_byte_len,
                actual: logical.len(),
            });
        }
        if self.trailing_byte_padding_bits > 0
            && logical
                .last()
                .is_some_and(|last| *last >> (8 - self.trailing_byte_padding_bits) != 0)
        {
            return Err(NativePackedRowError::NonzeroPadding);
        }
        Ok(())
    }

    /// Validate exact row stride and the zero-padding portion of one row.
    #[implements("FR-101-AC-21")]
    pub fn validate_padded_row(&self, row: &[u8]) -> Result<(), NativePackedRowError> {
        if !self.has_valid_row_dimensions() {
            return Err(NativePackedRowError::InvalidLayout);
        }
        NativePackedRowShape {
            logical_byte_len: self.logical_byte_len,
            row_stride_bytes: self.row_stride_bytes,
            trailing_byte_padding_bits: self.trailing_byte_padding_bits,
        }
        .validate_padded_row(row)
    }
}

/// One immutable object row in the stable packed-layout view.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativePackedObjectRow {
    /// Canonical fixed identity. Runtime presence and variant do not change it.
    pub identity: NativeObjectIdentity,
    /// Bit offset of the runtime membership bit.
    pub presence_bit_offset: usize,
    /// Bit offset of the runtime variant tag.
    pub variant_tag_bit_offset: usize,
    /// Width of the runtime variant tag in bits.
    pub variant_tag_bit_width: u8,
    /// Admitted variants and their field codes in declaration order.
    pub variants: Vec<NativePackedVariantRow>,
}

/// One variant row and its ordered fields.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativePackedVariantRow {
    /// Checked variant declaration identity.
    pub declaration: DeclarationKey,
    /// Fields in checked effective-attribute order.
    pub fields: Vec<NativePackedFieldCode>,
}

/// One field's exact packed region and injective finite code.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativePackedFieldCode {
    /// Stable field slot shared across variants.
    pub index: u32,
    /// Checked field declaration identity.
    pub declaration: DeclarationKey,
    /// Start of the field region, including the optional-presence bit when set.
    pub bit_offset: usize,
    /// Total field width, including the optional-presence bit when set.
    pub bit_width: u8,
    /// Payload start after the optional-presence bit, when present.
    pub value_bit_offset: usize,
    /// Payload width excluding the optional-presence bit.
    pub value_bit_width: u8,
    /// Whether the first bit is an optional-presence bit.
    pub optional: bool,
    /// Injective finite encoding of the field value payload.
    pub finite_code: NativeFiniteCode,
}

/// Exact finite code mapping for one checked scalar domain.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeFiniteCode {
    /// `false = 0`, `true = 1`.
    BooleanZeroOne,
    /// The exact 64-bit IEEE-754 payload is retained unchanged.
    Binary64BitPattern,
    /// Integer ordinal is the mathematical value minus the lower bound in
    /// the bound `NativeValueDomain::Integer`. Exact bounds live in the model
    /// context and are not duplicated in this packed-code descriptor.
    IntegerOffsetFromLower,
    /// Enum ordinal follows checked declaration order.
    EnumerationOrdinal {
        /// Enum declaration identity.
        declaration: NodeKey,
        /// Members in their checked declaration order.
        variants: Vec<VariantId>,
    },
    /// Reference ordinal follows the canonical reference identity list.
    ReferenceOrdinal {
        /// Declared reference target.
        target: filament_exact::EffectiveId,
        /// Valid identities in canonical order.
        identities: Vec<NativeReferenceIdentity>,
    },
    /// Two-bit tag: `Null = 0`, `None = 1`, `Some = 2`, `3` invalid; Some is
    /// followed by the recursively encoded payload.
    OptionalNullNoneSome {
        /// Injective payload code.
        /// This is a triomphe Arc so the fallible projector can report
        /// allocation failure rather than abort while building nested code.
        inner: triomphe::Arc<NativeFiniteCode>,
    },
}

fn packed_view_from_owner(
    owner: &super::packed::PackedLayoutView,
    objects: Vec<NativePackedObjectRow>,
    references: Vec<NativeReferenceIdentity>,
) -> Result<NativePackedLayoutView, NativePackedLayoutViewError> {
    let dimensions = packed_row_dimensions(owner.bit_len)?;
    Ok(NativePackedLayoutView {
        format_version: 1,
        bit_len: owner.bit_len,
        logical_byte_len: dimensions.logical_byte_len,
        row_stride_bytes: dimensions.row_stride_bytes,
        byte_order: NativePackedByteOrder::LittleEndian,
        bit_order: NativePackedBitOrder::LeastSignificantBitFirst,
        word_width_bits: owner.word_width_bits,
        word_order: NativePackedWordOrder::LeastSignificantChunkFirst,
        word_count: dimensions.word_count,
        trailing_word_padding_bits: dimensions.trailing_word_padding_bits,
        trailing_byte_padding_bits: dimensions.trailing_byte_padding_bits,
        trailing_row_padding_bytes: dimensions.trailing_row_padding_bytes,
        objects,
        references,
        successor_order: NativeSuccessorIdentityOrder {
            operations: NativeOperationIdentityOrder::DeclaringTypeThenNameBytes,
            receivers: NativeReceiverIdentityOrder::PopulationThenObjectKey,
            parameters: NativeParameterIdentityOrder::DeclarationOrderLastFastest,
            frame_candidates:
                NativeFrameCandidateIdentityOrder::FrameMembershipThenFinalStateFieldsLastFastest,
            duplicates: NativeSuccessorDuplicatePolicy::PreserveOccurrences,
        },
    })
}

#[derive(Clone, Copy)]
struct PackedRowDimensions {
    logical_byte_len: usize,
    word_count: usize,
    row_stride_bytes: usize,
    trailing_word_padding_bits: u8,
    trailing_byte_padding_bits: u8,
    trailing_row_padding_bytes: usize,
}

/// Allocation-free dimensions needed to validate an evaluator-owned padded row.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativePackedRowShape {
    logical_byte_len: usize,
    row_stride_bytes: usize,
    trailing_byte_padding_bits: u8,
}

impl NativePackedRowShape {
    /// Logical payload byte count before whole-word row padding.
    #[must_use]
    pub const fn logical_byte_len(self) -> usize {
        self.logical_byte_len
    }

    /// Physical row size in bytes, including zero padding to complete words.
    #[must_use]
    pub const fn row_stride_bytes(self) -> usize {
        self.row_stride_bytes
    }

    /// Validate row length and all zero padding required by packed v1.
    #[implements("FR-101-AC-21")]
    pub fn validate_padded_row(self, row: &[u8]) -> Result<(), NativePackedRowError> {
        if row.len() != self.row_stride_bytes {
            return Err(NativePackedRowError::RowStrideLength {
                expected: self.row_stride_bytes,
                actual: row.len(),
            });
        }
        if self.trailing_byte_padding_bits > 0
            && self.logical_byte_len > 0
            && row
                .get(self.logical_byte_len - 1)
                .is_some_and(|last| *last >> (8 - self.trailing_byte_padding_bits) != 0)
        {
            return Err(NativePackedRowError::NonzeroPadding);
        }
        if row[self.logical_byte_len..].iter().any(|byte| *byte != 0) {
            return Err(NativePackedRowError::NonzeroPadding);
        }
        Ok(())
    }
}

fn packed_row_dimensions(
    bit_len: usize,
) -> Result<PackedRowDimensions, NativePackedLayoutViewError> {
    let logical_byte_len = (bit_len / 8)
        .checked_add(usize::from(bit_len % 8 != 0))
        .ok_or(NativePackedLayoutViewError::InvalidDimensions)?;
    let word_count = super::packed::packed_word_count(bit_len)
        .ok_or(NativePackedLayoutViewError::InvalidDimensions)?;
    let row_stride_bytes = word_count
        .checked_mul(8)
        .ok_or(NativePackedLayoutViewError::InvalidDimensions)?;
    let trailing_row_padding_bytes = row_stride_bytes
        .checked_sub(logical_byte_len)
        .ok_or(NativePackedLayoutViewError::InvalidDimensions)?;
    Ok(PackedRowDimensions {
        logical_byte_len,
        word_count,
        row_stride_bytes,
        trailing_word_padding_bits: ((64 - bit_len % 64) % 64) as u8,
        trailing_byte_padding_bits: ((8 - bit_len % 8) % 8) as u8,
        trailing_row_padding_bytes,
    })
}

fn native_finite_code(
    code: &super::packed::PackedValueCode,
    references: &mut Vec<NativeReferenceIdentity>,
) -> Result<NativeFiniteCode, NativePackedLayoutViewError> {
    use super::packed::PackedValueCode;
    Ok(match code {
        PackedValueCode::Boolean => NativeFiniteCode::BooleanZeroOne,
        PackedValueCode::Binary64 => NativeFiniteCode::Binary64BitPattern,
        PackedValueCode::Integer { .. } => NativeFiniteCode::IntegerOffsetFromLower,
        PackedValueCode::Enum {
            declaration,
            variants,
            ..
        } => NativeFiniteCode::EnumerationOrdinal {
            declaration: declaration.clone(),
            variants: try_copy_vec(variants)?,
        },
        PackedValueCode::Reference {
            target,
            references: values,
            ..
        } => {
            let mut identities = Vec::new();
            identities
                .try_reserve_exact(values.len())
                .map_err(|_| NativePackedLayoutViewError::OwnerAllocation)?;
            for reference in values {
                identities.push(NativeReferenceIdentity {
                    reference: reference.clone(),
                });
            }
            references
                .try_reserve(identities.len())
                .map_err(|_| NativePackedLayoutViewError::OwnerAllocation)?;
            references.extend(identities.iter().cloned());
            NativeFiniteCode::ReferenceOrdinal {
                target: target.clone(),
                identities,
            }
        }
        PackedValueCode::Option { payload } => NativeFiniteCode::OptionalNullNoneSome {
            inner: try_shared(native_finite_code(payload, references)?)?,
        },
    })
}

impl NativeStateLayout {
    /// Return the fixed row dimensions without allocating or copying the
    /// layout's identity and finite-domain tables.
    #[implements("FR-101-AC-21")]
    pub fn packed_row_shape(&self) -> Result<NativePackedRowShape, NativePackedLayoutViewError> {
        let dimensions = packed_row_dimensions(self.bit_len)?;
        Ok(NativePackedRowShape {
            logical_byte_len: dimensions.logical_byte_len,
            row_stride_bytes: dimensions.row_stride_bytes,
            trailing_byte_padding_bits: dimensions.trailing_byte_padding_bits,
        })
    }

    /// Project the evaluator-owned checked layout into the stable shared
    /// backend view. No packing or state bytes are generated here.
    #[must_use]
    pub fn packed_view(&self) -> Result<NativePackedLayoutView, NativePackedLayoutViewError> {
        let dimensions = packed_row_dimensions(self.bit_len)?;
        let mut objects = Vec::new();
        objects
            .try_reserve_exact(self.objects.len())
            .map_err(|_| NativePackedLayoutViewError::OwnerAllocation)?;
        for object in &self.objects {
            let mut variants = Vec::new();
            variants
                .try_reserve_exact(object.variants.len())
                .map_err(|_| NativePackedLayoutViewError::OwnerAllocation)?;
            for variant in &object.variants {
                let mut fields = Vec::new();
                fields
                    .try_reserve_exact(variant.fields.len())
                    .map_err(|_| NativePackedLayoutViewError::OwnerAllocation)?;
                for field in &variant.fields {
                    fields.push(NativePackedFieldCode {
                        index: field.index,
                        declaration: try_declaration_key(&field.declaration)?,
                        bit_offset: field.bit_offset,
                        bit_width: field.bit_width,
                        value_bit_offset: field
                            .bit_offset
                            .checked_add(usize::from(field.optional))
                            .ok_or(NativePackedLayoutViewError::InvalidDimensions)?,
                        value_bit_width: field
                            .bit_width
                            .checked_sub(u8::from(field.optional))
                            .ok_or(NativePackedLayoutViewError::InvalidDimensions)?,
                        optional: field.optional,
                        finite_code: try_finite_code(&field.domain)?,
                    });
                }
                variants.push(NativePackedVariantRow {
                    declaration: try_declaration_key(&variant.declaration)?,
                    fields,
                });
            }
            objects.push(NativePackedObjectRow {
                identity: NativeObjectIdentity {
                    population: try_declaration_key(&object.identity.population)?,
                    key: try_copy_vec(&object.identity.key)?,
                    universe: object.identity.universe.clone(),
                },
                presence_bit_offset: object.presence_bit,
                variant_tag_bit_offset: object.variant_bit,
                variant_tag_bit_width: object.variant_width,
                variants,
            });
        }
        let mut references = Vec::new();
        references
            .try_reserve_exact(self.references.len())
            .map_err(|_| NativePackedLayoutViewError::OwnerAllocation)?;
        references.extend(self.references.iter().cloned());
        Ok(NativePackedLayoutView {
            format_version: 1,
            bit_len: self.bit_len,
            logical_byte_len: dimensions.logical_byte_len,
            row_stride_bytes: dimensions.row_stride_bytes,
            byte_order: NativePackedByteOrder::LittleEndian,
            bit_order: NativePackedBitOrder::LeastSignificantBitFirst,
            word_width_bits: 64,
            word_order: NativePackedWordOrder::LeastSignificantChunkFirst,
            word_count: dimensions.word_count,
            trailing_word_padding_bits: dimensions.trailing_word_padding_bits,
            trailing_byte_padding_bits: dimensions.trailing_byte_padding_bits,
            trailing_row_padding_bytes: dimensions.trailing_row_padding_bytes,
            objects,
            references,
            successor_order: NativeSuccessorIdentityOrder {
                operations: NativeOperationIdentityOrder::DeclaringTypeThenNameBytes,
                receivers: NativeReceiverIdentityOrder::PopulationThenObjectKey,
                parameters: NativeParameterIdentityOrder::DeclarationOrderLastFastest,
                frame_candidates:
                    NativeFrameCandidateIdentityOrder::FrameMembershipThenFinalStateFieldsLastFastest,
                duplicates: NativeSuccessorDuplicatePolicy::PreserveOccurrences,
            },
        })
    }

    /// Project the evaluator-owned checked layout after charging the caller's
    /// preparation meter for every retained object, variant, field, and
    /// nested finite-domain identity. The projection itself is performed once
    /// after this bounded preflight, so callers can retain and reuse its result
    /// without repeating an unmetered deep clone for each observed clause.
    #[implements("FR-1070-AC-16")]
    pub fn packed_view_metered<E>(
        &self,
        visit: &mut impl FnMut() -> Result<(), E>,
        retain: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<NativePackedLayoutView, NativePackedLayoutProjectionError<E>> {
        self.admit_packed_view_metered(visit, retain)?;
        self.packed_view().map_err(|error| match error {
            NativePackedLayoutViewError::OwnerAllocation => {
                NativePackedLayoutProjectionError::Allocation
            }
            error => NativePackedLayoutProjectionError::Layout(error),
        })
    }

    /// Charge the complete packed-view projection against a caller without
    /// allocating or copying the descriptor. Cached consumers use this to
    /// revalidate a retained view under a distinct caller's current limits.
    #[implements("FR-1070-AC-16")]
    pub fn admit_packed_view_metered<E>(
        &self,
        visit: &mut impl FnMut() -> Result<(), E>,
        retain: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<(), NativePackedLayoutProjectionError<E>> {
        visit().map_err(NativePackedLayoutProjectionError::Meter)?;
        for object in &self.objects {
            visit().map_err(NativePackedLayoutProjectionError::Meter)?;
            for variant in &object.variants {
                visit().map_err(NativePackedLayoutProjectionError::Meter)?;
                for field in &variant.fields {
                    visit().map_err(NativePackedLayoutProjectionError::Meter)?;
                    meter_native_domain(&field.domain, visit).map_err(|error| match error {
                        NativeIrExportError::Meter(error) => {
                            NativePackedLayoutProjectionError::Meter(error)
                        }
                        _ => NativePackedLayoutProjectionError::Layout(
                            NativePackedLayoutViewError::InvalidDimensions,
                        ),
                    })?;
                }
            }
        }
        for _ in &self.references {
            visit().map_err(NativePackedLayoutProjectionError::Meter)?;
        }
        let bytes = u64::try_from(
            native_packed_view_bytes(self)
                .map_err(|_| NativePackedLayoutProjectionError::SizeOverflow)?,
        )
        .map_err(|_| NativePackedLayoutProjectionError::SizeOverflow)?;
        retain(bytes).map_err(NativePackedLayoutProjectionError::Meter)?;
        Ok(())
    }
}

fn meter_native_domain<E>(
    domain: &NativeValueDomain,
    meter: &mut impl FnMut() -> Result<(), E>,
) -> Result<(), NativeIrExportError<E>> {
    meter().map_err(NativeIrExportError::Meter)?;
    match domain {
        NativeValueDomain::Enumeration { variants, .. } => {
            for _ in variants {
                meter().map_err(NativeIrExportError::Meter)?;
            }
        }
        NativeValueDomain::Reference { identities, .. } => {
            for _ in identities {
                meter().map_err(NativeIrExportError::Meter)?;
            }
        }
        NativeValueDomain::Optional { inner, .. } => meter_native_domain(inner, meter)?,
        NativeValueDomain::Boolean
        | NativeValueDomain::Binary64
        | NativeValueDomain::Integer { .. } => {}
    }
    Ok(())
}

fn native_packed_view_bytes(
    layout: &NativeStateLayout,
) -> Result<usize, NativeIrExportError<core::convert::Infallible>> {
    fn add(total: &mut usize, bytes: usize) -> Option<()> {
        *total = total.checked_add(bytes)?;
        Some(())
    }
    fn array(count: usize, element: usize) -> Option<usize> {
        count.checked_mul(element)
    }
    // Include allocator bookkeeping with each owned clone payload. This is a
    // portable conservative allowance, not a claim about a particular allocator.
    fn allocation(payload: usize) -> Option<usize> {
        payload.checked_add(2 * std::mem::size_of::<usize>())
    }
    fn string(length: usize) -> Option<usize> {
        allocation(length)
    }
    fn declaration_bytes(key: &DeclarationKey) -> Option<usize> {
        std::mem::size_of::<DeclarationKey>()
            .checked_add(string(key.package.len())?)?
            .checked_add(string(key.node.len())?)
    }
    fn reference(identity: &NativeReferenceIdentity) -> Option<usize> {
        // ObjectReference components are retained StorageBox/Arc handles;
        // cloning them shares the already-owned identity payloads.
        std::mem::size_of::<NativeReferenceIdentity>()
            .checked_add(std::mem::size_of::<filament_exact::ObjectReference>())
    }
    fn finite_code(domain: &NativeValueDomain) -> Option<usize> {
        let mut bytes = std::mem::size_of::<NativeFiniteCode>();
        match domain {
            NativeValueDomain::Enumeration { variants, .. } => {
                // Enum declaration is a NodeKey whose clone shares its Arc.
                add(&mut bytes, std::mem::size_of::<filament_exact::NodeKey>())?;
                add(
                    &mut bytes,
                    allocation(array(
                        variants.len(),
                        std::mem::size_of::<filament_exact::VariantId>(),
                    )?)?,
                )?;
            }
            NativeValueDomain::Reference { target, identities } => {
                // EffectiveId is a shared StorageBox handle when cloned.
                add(&mut bytes, std::mem::size_of_val(target))?;
                add(
                    &mut bytes,
                    allocation(array(
                        identities.len(),
                        std::mem::size_of::<NativeReferenceIdentity>(),
                    )?)?,
                )?;
                for identity in identities {
                    add(&mut bytes, reference(identity)?)?;
                }
            }
            NativeValueDomain::Optional { inner, .. } => {
                add(&mut bytes, allocation(finite_code(inner)?)?)?;
            }
            NativeValueDomain::Boolean
            | NativeValueDomain::Binary64
            | NativeValueDomain::Integer { .. } => {}
        }
        Some(bytes)
    }

    let mut bytes = std::mem::size_of::<NativePackedLayoutView>()
        .checked_add(std::mem::size_of::<triomphe::Arc<NativePackedLayoutView>>())
        .and_then(allocation)
        .ok_or(NativeIrExportError::UnrepresentableLayout)?;
    add(
        &mut bytes,
        array(
            layout.objects.len(),
            std::mem::size_of::<NativePackedObjectRow>(),
        )
        .and_then(allocation)
        .ok_or(NativeIrExportError::UnrepresentableLayout)?,
    )
    .ok_or(NativeIrExportError::UnrepresentableLayout)?;
    add(
        &mut bytes,
        array(
            layout.references.len(),
            std::mem::size_of::<NativeReferenceIdentity>(),
        )
        .and_then(allocation)
        .ok_or(NativeIrExportError::UnrepresentableLayout)?,
    )
    .ok_or(NativeIrExportError::UnrepresentableLayout)?;
    for identity in &layout.references {
        add(
            &mut bytes,
            reference(identity).ok_or(NativeIrExportError::UnrepresentableLayout)?,
        )
        .ok_or(NativeIrExportError::UnrepresentableLayout)?;
    }
    for object in &layout.objects {
        add(
            &mut bytes,
            declaration_bytes(&object.identity.population)
                .and_then(|size| size.checked_add(string(object.identity.key.len())?))
                .and_then(|size| {
                    size.checked_add(
                        object
                            .identity
                            .universe
                            .as_ref()
                            .map_or(0, |_| std::mem::size_of::<filament_exact::NodeKey>()),
                    )
                })
                .ok_or(NativeIrExportError::UnrepresentableLayout)?,
        )
        .ok_or(NativeIrExportError::UnrepresentableLayout)?;
        add(
            &mut bytes,
            array(
                object.variants.len(),
                std::mem::size_of::<NativePackedVariantRow>(),
            )
            .and_then(allocation)
            .ok_or(NativeIrExportError::UnrepresentableLayout)?,
        )
        .ok_or(NativeIrExportError::UnrepresentableLayout)?;
        for variant in &object.variants {
            add(
                &mut bytes,
                array(
                    variant.fields.len(),
                    std::mem::size_of::<NativePackedFieldCode>(),
                )
                .and_then(allocation)
                .and_then(|size| size.checked_add(std::mem::size_of::<NativePackedVariantRow>()))
                .and_then(|size| size.checked_add(declaration_bytes(&variant.declaration)?))
                .ok_or(NativeIrExportError::UnrepresentableLayout)?,
            )
            .ok_or(NativeIrExportError::UnrepresentableLayout)?;
            for field in &variant.fields {
                add(
                    &mut bytes,
                    declaration_bytes(&field.declaration)
                        .and_then(|size| size.checked_add(finite_code(&field.domain)?))
                        .ok_or(NativeIrExportError::UnrepresentableLayout)?,
                )
                .ok_or(NativeIrExportError::UnrepresentableLayout)?;
            }
        }
    }
    Ok(bytes)
}

fn try_copy_vec<T: Clone>(values: &[T]) -> Result<Vec<T>, NativePackedLayoutViewError> {
    let mut copied = Vec::new();
    copied
        .try_reserve_exact(values.len())
        .map_err(|_| NativePackedLayoutViewError::OwnerAllocation)?;
    copied.extend(values.iter().cloned());
    Ok(copied)
}

fn try_copy_string(value: &str) -> Result<String, NativePackedLayoutViewError> {
    let mut copied = String::new();
    copied
        .try_reserve_exact(value.len())
        .map_err(|_| NativePackedLayoutViewError::OwnerAllocation)?;
    copied.push_str(value);
    Ok(copied)
}

fn try_declaration_key(
    key: &DeclarationKey,
) -> Result<DeclarationKey, NativePackedLayoutViewError> {
    Ok(DeclarationKey {
        package: try_copy_string(&key.package)?,
        node: try_copy_string(&key.node)?,
    })
}

fn try_object_identity(
    identity: &NativeObjectIdentity,
) -> Result<NativeObjectIdentity, NativePackedLayoutViewError> {
    Ok(NativeObjectIdentity {
        population: try_declaration_key(&identity.population)?,
        key: try_copy_vec(&identity.key)?,
        universe: identity.universe.clone(),
    })
}

fn try_shared<T>(value: T) -> Result<triomphe::Arc<T>, NativePackedLayoutViewError> {
    triomphe::Arc::try_new(value).map_err(|_| NativePackedLayoutViewError::OwnerAllocation)
}

fn try_finite_code(
    domain: &NativeValueDomain,
) -> Result<NativeFiniteCode, NativePackedLayoutViewError> {
    Ok(match domain {
        NativeValueDomain::Boolean => NativeFiniteCode::BooleanZeroOne,
        NativeValueDomain::Binary64 => NativeFiniteCode::Binary64BitPattern,
        NativeValueDomain::Integer { .. } => NativeFiniteCode::IntegerOffsetFromLower,
        NativeValueDomain::Enumeration {
            declaration,
            variants,
            ..
        } => NativeFiniteCode::EnumerationOrdinal {
            declaration: declaration.clone(),
            variants: try_copy_vec(variants)?,
        },
        NativeValueDomain::Reference { target, identities } => NativeFiniteCode::ReferenceOrdinal {
            target: target.clone(),
            identities: try_copy_vec(identities)?,
        },
        NativeValueDomain::Optional { inner, .. } => NativeFiniteCode::OptionalNullNoneSome {
            inner: try_shared(try_finite_code(inner)?)?,
        },
    })
}

/// A stable checked source locus carried by copied IR nodes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeSourceLocus {
    /// Owning checked declaration or clause occurrence.
    pub declaration: DeclarationKey,
    /// The checked declaration or smallest checked expression occurrence.
    pub node: NativeIrNodeIdentity,
    /// Artifact identity when the package retained it.
    pub artifact_id: Option<String>,
    /// Authored source coordinates when retained by checking.
    pub coordinates: Option<SourceCoordinates>,
}

/// Stable checked identity for a declaration or one checked expression node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeIrNodeIdentity {
    /// A checked declaration occurrence.
    Declaration(DeclarationKey),
    /// A checked state clause not admitted by native profile v1.
    Clause(NodeKey),
    /// A node in one checked clause body, distinguished by owner and arena id.
    Expression {
        /// Checked owning clause occurrence.
        owner: NodeKey,
        /// Arena index of the smallest expression child.
        index: u32,
        /// Authored expression path retained by the checked body.
        location: Option<ExpressionLocation>,
    },
}

/// One scalar local slot in an operation predicate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeParameter {
    /// Checked parameter name, including `self` when present on an
    /// operation-clause local binding.
    pub name: Option<String>,
    /// Checked parameter declaration, when authored as a declaration.
    pub declaration: Option<DeclarationKey>,
    /// Operation argument slot, in declaration order. Clause-local slots are
    /// carried separately by each `NativeClause`.
    pub slot: u32,
    /// Original declared type used to reconstruct typed transition arguments.
    /// Injective finite value domain.
    pub domain: NativeValueDomain,
}

/// Value observed by a checked scalar expression.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeObservation {
    /// Current state value.
    Current,
    /// Operation pre-state value.
    Pre,
    /// Operation post-state value.
    Post,
}

/// One node in the checked scalar expression arena. Child indices refer only
/// to earlier nodes, so lowering can visit each node once in source arena
/// order and preserve short-circuit connectives.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeExpression {
    /// Scalar or recursively optional literal.
    Literal(NativeLiteral),
    /// Test whether an optional value is present.
    Present(usize),
    /// Read the payload of a statically admitted present option.
    Unwrap(usize),
    /// Evaluate the wrapped field reads against the operation pre-state.
    Pre(usize),
    /// Optional payload presence and child value.
    Some(usize),
    /// Operation local slot read.
    Local(u32),
    /// Exact integer widening that leaves the operand's packed rank unchanged.
    IntegerIdentity(usize),
    /// Add two ranks. The result origin is the sum of operand origins.
    IntegerAdd(usize, usize),
    /// Product with checked signed endpoints and rank relative to its minimum.
    IntegerMultiply(usize, usize),
    /// Nonnegative quotient by a positive literal, with dividend origin.
    IntegerQuotient(usize, u64, u64),
    /// Subtract using the reversed rank of the right operand.
    IntegerSubtract(usize, usize, u64),
    /// Mathematical remainder of a nonnegative value by a positive
    /// singleton divisor. The third operand is the dividend origin.
    IntegerModulo(usize, u64, u64),
    /// Checked narrowing to an admitted bounded-integer interval.
    Coerce {
        /// Operand node.
        value: usize,
        /// Inclusive lower endpoint.
        lower: String,
        /// Inclusive upper endpoint.
        upper: String,
    },
    /// State field read, with explicit observation.
    Field {
        /// Object-reference expression, `None` for the operation receiver.
        object: Option<usize>,
        /// Field's index in `NativeStateLayout`.
        field: u32,
        /// State version being read.
        observation: NativeObservation,
    },
    /// Boolean negation.
    Not(usize),
    /// Short-circuit conjunction.
    And(usize, usize),
    /// Short-circuit disjunction.
    Or(usize, usize),
    /// Short-circuit implication.
    Implies(usize, usize),
    /// Scalar equality.
    Equal(usize, usize),
    /// Scalar inequality.
    NotEqual(usize, usize),
    /// IEEE numerical equality, distinct from exact value identity.
    IeeeEqual(usize, usize),
    /// Bounded-integer less-than.
    Less(usize, usize),
    /// Bounded-integer less-than or equal.
    LessEqual(usize, usize),
    /// Bounded-integer greater-than.
    Greater(usize, usize),
    /// Bounded-integer greater-than or equal.
    GreaterEqual(usize, usize),
}

/// A literal value in the injective scalar profile.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeLiteral {
    /// Boolean value.
    Boolean(bool),
    /// Complete binary64 bit pattern.
    Binary64(u64),
    /// Exact integer value.
    Integer(u64),
    /// Enum ordinal in its checked declaration.
    EnumMember(u32),
    /// Fixed object identity ordinal.
    ObjectIdentity(u32),
    /// Explicit null for a nullable option slot.
    Null,
    /// Absent optional value.
    None,
    /// Present optional payload.
    Some(Box<Self>),
}

/// One copied node and the authored locus that justifies its semantics.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeExpressionNode {
    /// Admitted operation.
    pub expression: NativeExpression,
    /// The checked finite result domain used by packing/lowering.
    pub domain: NativeValueDomain,
    /// Checked declaration and source coordinates.
    pub locus: NativeSourceLocus,
}

/// A checked Boolean clause flattened to a topological expression arena.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeClause {
    /// Authored clause name used by FR-120 findings.
    pub name: String,
    /// Stable clause identity.
    pub identity: NodeKey,
    /// Clause owner and source locus.
    pub locus: NativeSourceLocus,
    /// Clause-local parameters in checked slot order.
    pub parameters: Vec<NativeParameter>,
    /// Every checked node in source arena order.
    pub nodes: Vec<NativeExpressionNode>,
    /// Root index in `nodes`.
    pub root: usize,
}

/// The read-only checked representation of one clause body on either
/// admission route. Source bodies are borrowed; package projections retain
/// their admitted evaluator nodes without reconstructing source text.
pub(crate) enum NativeClauseSource<'a> {
    /// Source-checked body.
    Checked(&'a CheckedBody),
    /// Package-native checked projection.
    Package(fsl_package_read::BareStateClause),
}

impl NativeClause {
    /// Copy one checked body into the native scalar arena, charging exactly
    /// once before each checked node visit. The caller supplies only identity
    /// lookups derived from the admitted state layout; source text is never
    /// read or reparsed.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-1070-AC-5")]
    pub(crate) fn from_checked_body<E>(
        body: &CheckedBody,
        fixed: Option<(&filament_checked::CheckedGraph, &NativeStateLayout)>,
        name: String,
        identity: NodeKey,
        declaration: DeclarationKey,
        parameters: Vec<NativeParameter>,
        observation: NativeObservation,
        guards: &[NativeClause],
        artifact_id: Option<String>,
        coordinates: Option<SourceCoordinates>,
        mut field_index: impl FnMut(&filament_semantic_value::declaration::FieldRef) -> Option<u32>,
        mut field_domain: impl FnMut(
            &filament_semantic_value::declaration::FieldRef,
            &mut dyn FnMut() -> Result<(), E>,
        )
            -> Result<Option<NativeValueDomain>, NativeIrExportError<E>>,
        mut reference_index: impl FnMut(&filament_exact::EffectiveId, &[u8]) -> Option<u32>,
        mut reference_value_index: impl FnMut(&filament_exact::ObjectReference) -> Option<u32>,
        mut value_domain: impl FnMut(
            &ValueType,
            &mut dyn FnMut() -> Result<(), E>,
        ) -> Result<NativeValueDomain, NativeDomainFailure<E>>,
        integer_bound: &mut impl FnMut(
            &Integer,
        )
            -> Result<(String, Arc<Integer>), NativeIrExportError<E>>,
        integer_ordinal: &mut impl FnMut(
            &Integer,
            &Integer,
            &Integer,
        ) -> Result<Option<u64>, NativeIrExportError<E>>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Self, NativeIrExportError<E>> {
        let mut checked_nodes = Vec::with_capacity(body.len());
        let mut work = |_: u64| Ok::<(), NativeIrExportError<E>>(());
        body.try_for_each_node_with_work(&mut work, &mut |node| {
            meter().map_err(NativeIrExportError::Meter)?;
            checked_nodes.push(specialize::Item {
                node,
                term: specialize::Term::Original,
            });
            Ok(())
        })?;
        use specialize::Term;
        let mut root = body.root().id().index();
        if let Some((graph, layout)) = fixed {
            if checked_nodes.iter().any(|item| {
                matches!(
                    item.node.kind(),
                    NodeKind::Call { .. } | NodeKind::Query { .. }
                )
            }) {
                let locus = NativeSourceLocus {
                    declaration: declaration.clone(),
                    node: NativeIrNodeIdentity::Clause(identity.clone()),
                    artifact_id: None,
                    coordinates: None,
                };
                (checked_nodes, root) =
                    specialize::expand(body.root(), graph, layout, &locus, meter)?;
            }
        }
        let mut nodes = Vec::with_capacity(checked_nodes.len());
        let mut narrowings = Vec::new();
        for (index, specialize::Item { node, term }) in checked_nodes.into_iter().enumerate() {
            let Ok(index_u32) = u32::try_from(index) else {
                return Err(NativeIrExportError::UnrepresentableLayout);
            };
            let locus = NativeSourceLocus {
                declaration: declaration.clone(),
                node: NativeIrNodeIdentity::Expression {
                    owner: identity.clone(),
                    index: index_u32,
                    location: Some(node.location().clone()),
                },
                artifact_id: artifact_id.clone(),
                coordinates: coordinates.clone(),
            };
            let children = match term {
                Term::Original => None,
                Term::Node(children) => Some(children),
                _ => {
                    let (expression, domain) = match term {
                        Term::Member(rank) => {
                            let (_, layout) =
                                fixed.ok_or(NativeIrExportError::UnrepresentableLayout)?;
                            let reference = &layout.references[rank as usize].reference;
                            (
                                NativeExpression::Literal(NativeLiteral::ObjectIdentity(rank)),
                                NativeValueDomain::Reference {
                                    target: reference.object_type().clone(),
                                    identities: layout.references.clone(),
                                },
                            )
                        }
                        Term::Boolean(value) => (
                            NativeExpression::Literal(NativeLiteral::Boolean(value)),
                            NativeValueDomain::Boolean,
                        ),
                        Term::Fold(true, a, b) => {
                            (NativeExpression::And(a, b), NativeValueDomain::Boolean)
                        }
                        Term::Fold(false, a, b) => {
                            (NativeExpression::Or(a, b), NativeValueDomain::Boolean)
                        }
                        _ => return Err(NativeIrExportError::UnrepresentableLayout),
                    };
                    nodes.push(NativeExpressionNode {
                        expression,
                        domain,
                        locus,
                    });
                    continue;
                }
            };
            let child = |id: filament_checked::node::NodeId| match &children {
                None => id.index(),
                Some(map) => map
                    .iter()
                    .find(|(key, _)| *key == id.index())
                    .map_or(usize::MAX, |(_, index)| *index),
            };
            let domain = expression_domain(
                node.kind(),
                child,
                node.value_type(),
                &nodes,
                &parameters,
                &locus,
                &mut field_domain,
                &mut value_domain,
                integer_bound,
                meter,
            )?;
            let expression = lower_expression(
                node.kind(),
                child,
                &domain,
                &nodes,
                observation,
                locus.clone(),
                &mut field_index,
                &mut reference_index,
                &mut reference_value_index,
                integer_ordinal,
            )?;
            let member = fixed.is_some()
                && matches!(&expression, NativeExpression::Field { object: Some(index), .. }
                if matches!(nodes.get(*index).map(|node| &node.expression), Some(NativeExpression::Literal(NativeLiteral::ObjectIdentity(_)))));
            if !member {
                if let Err(error) =
                    validate_total_expression(&expression, &domain, &nodes, &parameters, &locus)
                {
                    if !matches!(expression, NativeExpression::Coerce { .. }) {
                        return Err(error);
                    }
                    narrowings.push(index);
                }
            }
            nodes.push(NativeExpressionNode {
                expression,
                domain,
                locus,
            });
        }
        checked_narrowing::prove(&mut nodes, root, &narrowings, &parameters, guards, meter)?;
        Ok(Self {
            name,
            identity: identity.clone(),
            locus: NativeSourceLocus {
                declaration,
                node: NativeIrNodeIdentity::Expression {
                    owner: identity,
                    index: u32::try_from(root)
                        .map_err(|_| NativeIrExportError::UnrepresentableLayout)?,
                    location: Some(body.root().location().clone()),
                },
                artifact_id,
                coordinates,
            },
            parameters,
            nodes,
            root,
        })
    }

    /// Copy a package-native admitted projection without reconstructing a
    /// source graph. Child indices and checked domains come from the reader's
    /// projection arena itself.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-1070-AC-5")]
    pub(crate) fn from_projection<E>(
        projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
        name: String,
        identity: NodeKey,
        declaration: DeclarationKey,
        parameters: Vec<NativeParameter>,
        observation: NativeObservation,
        guards: &[NativeClause],
        artifact_id: Option<String>,
        coordinates: Option<SourceCoordinates>,
        mut field_index: impl FnMut(&filament_semantic_value::declaration::FieldRef) -> Option<u32>,
        mut field_domain: impl FnMut(
            &filament_semantic_value::declaration::FieldRef,
            &mut dyn FnMut() -> Result<(), E>,
        )
            -> Result<Option<NativeValueDomain>, NativeIrExportError<E>>,
        mut reference_index: impl FnMut(&filament_exact::EffectiveId, &[u8]) -> Option<u32>,
        mut reference_value_index: impl FnMut(&filament_exact::ObjectReference) -> Option<u32>,
        mut value_domain: impl FnMut(
            &ValueType,
            &mut dyn FnMut() -> Result<(), E>,
        ) -> Result<NativeValueDomain, NativeDomainFailure<E>>,
        integer_bound: &mut impl FnMut(
            &Integer,
        )
            -> Result<(String, Arc<Integer>), NativeIrExportError<E>>,
        integer_ordinal: &mut impl FnMut(
            &Integer,
            &Integer,
            &Integer,
        ) -> Result<Option<u64>, NativeIrExportError<E>>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Self, NativeIrExportError<E>> {
        let mut nodes = Vec::with_capacity(projection.nodes.len());
        let mut narrowings = Vec::new();
        for (index, projected) in projection.nodes.iter().enumerate() {
            meter().map_err(NativeIrExportError::Meter)?;
            let Ok(index_u32) = u32::try_from(index) else {
                return Err(NativeIrExportError::UnrepresentableLayout);
            };
            let locus = NativeSourceLocus {
                declaration: declaration.clone(),
                node: NativeIrNodeIdentity::Expression {
                    owner: identity.clone(),
                    index: index_u32,
                    location: None,
                },
                artifact_id: artifact_id.clone(),
                coordinates: coordinates.clone(),
            };
            let Some(checked_type) = projection.value_type(index) else {
                return Err(NativeIrExportError::UnrepresentableLayout);
            };
            let domain = expression_domain(
                &projected.kind,
                |child| child,
                checked_type,
                &nodes,
                &parameters,
                &locus,
                &mut field_domain,
                &mut value_domain,
                integer_bound,
                meter,
            )?;
            let expression = lower_expression(
                &projected.kind,
                |child| child,
                &domain,
                &nodes,
                observation,
                locus.clone(),
                &mut field_index,
                &mut reference_index,
                &mut reference_value_index,
                integer_ordinal,
            )?;
            if let Err(error) =
                validate_total_expression(&expression, &domain, &nodes, &parameters, &locus)
            {
                if !matches!(expression, NativeExpression::Coerce { .. }) {
                    return Err(error);
                }
                narrowings.push(index);
            }
            nodes.push(NativeExpressionNode {
                expression,
                domain,
                locus,
            });
        }
        let root = projection.root();
        checked_narrowing::prove(&mut nodes, root, &narrowings, &parameters, guards, meter)?;
        let Ok(root_index) = u32::try_from(root) else {
            return Err(NativeIrExportError::UnrepresentableLayout);
        };
        Ok(Self {
            name,
            identity: identity.clone(),
            locus: NativeSourceLocus {
                declaration,
                node: NativeIrNodeIdentity::Expression {
                    owner: identity,
                    index: root_index,
                    location: None,
                },
                artifact_id,
                coordinates,
            },
            parameters,
            nodes,
            root,
        })
    }
}

/// Use only evidence that bounds this occurrence. A literal has a singleton
/// domain even when its checked type is Integer. Keeping that exact value and
/// its comparison lets the relation use out-of-range equations and bounds.
pub(crate) fn clone_value_domain_metered<E, M>(
    domain: &NativeValueDomain,
    meter: &mut M,
) -> Result<NativeValueDomain, NativeIrExportError<E>>
where
    M: FnMut() -> Result<(), E> + ?Sized,
{
    Ok(match domain {
        NativeValueDomain::Boolean => NativeValueDomain::Boolean,
        NativeValueDomain::Binary64 => NativeValueDomain::Binary64,
        NativeValueDomain::Integer {
            lower,
            upper,
            lower_value,
            upper_value,
        } => {
            meter().map_err(NativeIrExportError::Meter)?;
            NativeValueDomain::Integer {
                lower: lower.clone(),
                upper: upper.clone(),
                lower_value: lower_value.clone(),
                upper_value: upper_value.clone(),
            }
        }
        NativeValueDomain::Enumeration {
            declaration,
            variants,
            ordered,
        } => {
            let mut copied = Vec::with_capacity(variants.len());
            for variant in variants {
                meter().map_err(NativeIrExportError::Meter)?;
                copied.push(variant.clone());
            }
            NativeValueDomain::Enumeration {
                declaration: declaration.clone(),
                variants: copied,
                ordered: *ordered,
            }
        }
        NativeValueDomain::Reference { target, identities } => {
            let mut copied = Vec::with_capacity(identities.len());
            for identity in identities {
                meter().map_err(NativeIrExportError::Meter)?;
                copied.push(identity.clone());
            }
            NativeValueDomain::Reference {
                target: target.clone(),
                identities: copied,
            }
        }
        NativeValueDomain::Optional { inner, depth } => {
            meter().map_err(NativeIrExportError::Meter)?;
            NativeValueDomain::Optional {
                inner: Box::new(clone_value_domain_metered(inner, meter)?),
                depth: *depth,
            }
        }
    })
}

#[allow(clippy::too_many_arguments)]
/// Prove a finite image before lowering mathematical integer arithmetic.
/// An endpoint that cannot be represented keeps the original refusal. In
/// particular an overflow never wraps around to a representable rank.
fn arithmetic_image<Child: Copy>(
    kind: &NodeKind<Child>,
    child: impl Fn(Child) -> usize,
    prior: &[NativeExpressionNode],
) -> Option<(NativeExpression, i64, i64)> {
    let endpoints = |i: usize| -> Option<(i64, i64)> {
        let NativeValueDomain::Integer { lower, upper, .. } = &prior.get(i)?.domain else {
            return None;
        };
        Some((lower.parse().ok()?, upper.parse().ok()?))
    };
    match kind {
        NodeKind::Arithmetic(operator, left, right) => {
            let (a, b) = (child(*left), child(*right));
            let (lo, hi) = endpoints(a)?;
            let (min, max) = endpoints(b)?;
            match operator {
                Arithmetic::Add => Some((
                    NativeExpression::IntegerAdd(a, b),
                    lo.checked_add(min)?,
                    hi.checked_add(max)?,
                )),
                Arithmetic::Subtract => Some((
                    NativeExpression::IntegerSubtract(a, b, max.abs_diff(min)),
                    lo.checked_sub(max)?,
                    hi.checked_sub(min)?,
                )),
                Arithmetic::Multiply => {
                    let products = [
                        lo.checked_mul(min)?,
                        lo.checked_mul(max)?,
                        hi.checked_mul(min)?,
                        hi.checked_mul(max)?,
                    ];
                    Some((
                        NativeExpression::IntegerMultiply(a, b),
                        *products.iter().min()?,
                        *products.iter().max()?,
                    ))
                }
            }
        }
        NodeKind::IntegerDivision {
            operator,
            left,
            right,
            selection,
        } => {
            let a = child(*left);
            let (lo, hi) = endpoints(a)?;
            let divisor = child(*right);
            if !matches!(prior.get(divisor)?.expression, NativeExpression::Literal(_)) {
                return None;
            }
            let (min, max) = endpoints(divisor)?;
            if min != max || min <= 0 || lo < 0 {
                return None;
            }
            // All three admitted division laws agree in this quadrant.
            match operator {
                IntegerDivisionOperator::Div if selection.is_some() => Some((
                    NativeExpression::IntegerQuotient(a, min as u64, lo as u64),
                    lo / min,
                    hi / min,
                )),
                IntegerDivisionOperator::Mod => Some((
                    NativeExpression::IntegerModulo(a, min as u64, lo as u64),
                    0,
                    min - 1,
                )),
                _ => None,
            }
        }
        _ => None,
    }
}

fn expression_domain<E, Child: Copy>(
    kind: &NodeKind<Child>,
    child: impl Fn(Child) -> usize,
    checked_type: &ValueType,
    prior: &[NativeExpressionNode],
    parameters: &[NativeParameter],
    locus: &NativeSourceLocus,
    field_domain: &mut impl FnMut(
        &filament_semantic_value::declaration::FieldRef,
        &mut dyn FnMut() -> Result<(), E>,
    ) -> Result<Option<NativeValueDomain>, NativeIrExportError<E>>,
    value_domain: &mut impl FnMut(
        &ValueType,
        &mut dyn FnMut() -> Result<(), E>,
    ) -> Result<NativeValueDomain, NativeDomainFailure<E>>,
    integer_bound: &mut impl FnMut(&Integer) -> Result<(String, Arc<Integer>), NativeIrExportError<E>>,
    meter: &mut impl FnMut() -> Result<(), E>,
) -> Result<NativeValueDomain, NativeIrExportError<E>> {
    if let NodeKind::Literal(literal) = kind {
        if let Value::Integer(value) = &literal.0 {
            meter().map_err(NativeIrExportError::Meter)?;
            meter().map_err(NativeIrExportError::Meter)?;
            let (bound, value) = integer_bound(value)?;
            return Ok(NativeValueDomain::Integer {
                lower: bound.clone(),
                upper: bound,
                lower_value: value.clone(),
                upper_value: value,
            });
        }
    }
    if matches!(checked_type, ValueType::Integer) {
        if let Some((_, lo, hi)) = arithmetic_image(kind, &child, prior) {
            meter().map_err(NativeIrExportError::Meter)?;
            let (lower, lower_value) = integer_bound(&Integer::from(lo))?;
            let (upper, upper_value) = integer_bound(&Integer::from(hi))?;
            return Ok(NativeValueDomain::Integer {
                lower,
                upper,
                lower_value,
                upper_value,
            });
        }
        let known = match kind {
            NodeKind::Attribute { field, .. } => field_domain(field, meter)?,
            NodeKind::Local(slot) => parameters
                .iter()
                .find(|parameter| Some(parameter.slot) == u32::try_from(*slot).ok())
                .map(|parameter| clone_value_domain_metered(&parameter.domain, meter))
                .transpose()?,
            NodeKind::Pre(operand) | NodeKind::ConvertScalar(_, operand) => prior
                .get(child(*operand))
                .map(|node| clone_value_domain_metered(&node.domain, meter))
                .transpose()?,
            _ => None,
        };
        if let Some(domain @ NativeValueDomain::Integer { .. }) = known {
            return Ok(domain);
        }
    }
    match value_domain(checked_type, meter) {
        Ok(domain) => Ok(domain),
        Err(NativeDomainFailure::Unsupported(kind)) => Err(NativeIrExportError::Unsupported {
            kind,
            locus: locus.clone(),
        }),
        Err(NativeDomainFailure::Export(error)) => Err(error),
    }
}

/// The rank-only backend admits total scalar operations. State field reads
/// use checked live bindings; successor preparation separately excludes
/// post-state reads where the frame can delete the bound object.
fn validate_total_expression<E>(
    expression: &NativeExpression,
    domain: &NativeValueDomain,
    prior: &[NativeExpressionNode],
    parameters: &[NativeParameter],
    locus: &NativeSourceLocus,
) -> Result<(), NativeIrExportError<E>> {
    let total = match *expression {
        NativeExpression::Unwrap(_) => false,
        NativeExpression::Field {
            object: Some(reference),
            ..
        } => {
            let Some(NativeExpression::Local(slot)) =
                prior.get(reference).map(|node| &node.expression)
            else {
                return Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::Expression,
                    locus: locus.clone(),
                });
            };
            parameters.iter().any(|parameter| {
                parameter.slot == *slot
                    && matches!(parameter.domain, NativeValueDomain::Reference { .. })
            })
        }
        NativeExpression::IntegerIdentity(operand) => prior
            .get(operand)
            .is_some_and(|node| &node.domain == domain),
        NativeExpression::Coerce { value, .. } => {
            let source = prior.get(value).map(|node| &node.domain);
            match (source, domain) {
                (
                    Some(NativeValueDomain::Integer {
                        lower_value,
                        upper_value,
                        ..
                    }),
                    NativeValueDomain::Integer {
                        lower_value: target_lower,
                        upper_value: target_upper,
                        ..
                    },
                ) => lower_value >= target_lower && upper_value <= target_upper,
                _ => false,
            }
        }
        _ => true,
    };
    if total {
        Ok(())
    } else {
        Err(NativeIrExportError::Unsupported {
            kind: NativeIrUnsupported::Expression,
            locus: locus.clone(),
        })
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_expression<E, Child: Copy>(
    kind: &NodeKind<Child>,
    child: impl Fn(Child) -> usize,
    domain: &NativeValueDomain,
    prior: &[NativeExpressionNode],
    observation: NativeObservation,
    locus: NativeSourceLocus,
    field_index: &mut impl FnMut(&filament_semantic_value::declaration::FieldRef) -> Option<u32>,
    reference_index: &mut impl FnMut(&filament_exact::EffectiveId, &[u8]) -> Option<u32>,
    reference_value_index: &mut impl FnMut(&filament_exact::ObjectReference) -> Option<u32>,
    integer_ordinal: &mut impl FnMut(
        &Integer,
        &Integer,
        &Integer,
    ) -> Result<Option<u64>, NativeIrExportError<E>>,
) -> Result<NativeExpression, NativeIrExportError<E>> {
    Ok(match kind {
        NodeKind::Literal(literal) => {
            if let (
                Value::Integer(value),
                NativeValueDomain::Integer {
                    lower_value,
                    upper_value,
                    ..
                },
            ) = (&literal.0, domain)
            {
                if value < lower_value.as_ref() || value > upper_value.as_ref() {
                    return Err(NativeIrExportError::Unsupported {
                        kind: NativeIrUnsupported::RequiresExplicitBound,
                        locus,
                    });
                }
            }
            let Some(literal) =
                native_literal(&literal.0, domain, reference_value_index, integer_ordinal)?
            else {
                return Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::ValueShape,
                    locus,
                });
            };
            NativeExpression::Literal(literal)
        }
        NodeKind::ReferenceLiteral {
            object_type,
            identity: key,
        } => {
            let Some(ordinal) = reference_index(object_type, key) else {
                return Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::RequiresExplicitBound,
                    locus,
                });
            };
            NativeExpression::Literal(NativeLiteral::ObjectIdentity(ordinal))
        }
        NodeKind::Local(slot) => {
            let Ok(slot) = u32::try_from(*slot) else {
                return Err(NativeIrExportError::UnrepresentableLayout);
            };
            NativeExpression::Local(slot)
        }
        NodeKind::Attribute {
            reference,
            field,
            optional: _,
            derefed: _,
        } => {
            let Some(field) = field_index(field) else {
                return Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::Expression,
                    locus,
                });
            };
            NativeExpression::Field {
                object: Some(child(*reference)),
                field,
                observation,
            }
        }
        NodeKind::Arithmetic(..) | NodeKind::IntegerDivision { .. } => {
            let Some((expression, lo, hi)) = arithmetic_image(kind, &child, prior) else {
                return Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::Expression,
                    locus,
                });
            };
            if !matches!(domain, NativeValueDomain::Integer {lower_value, upper_value, ..}
                if **lower_value == Integer::from(lo) && **upper_value == Integer::from(hi))
            {
                return Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::Expression,
                    locus,
                });
            }
            expression
        }
        NodeKind::Present(value) => NativeExpression::Present(child(*value)),
        NodeKind::Value(value) => NativeExpression::Unwrap(child(*value)),
        NodeKind::Pre(value) => NativeExpression::Pre(child(*value)),
        NodeKind::OptionSome(value) => NativeExpression::Some(child(*value)),
        NodeKind::ConvertScalar(_, value)
            if matches!(domain, NativeValueDomain::Integer { .. }) =>
        {
            NativeExpression::IntegerIdentity(child(*value))
        }
        NodeKind::Coerce(value, _) => {
            let NativeValueDomain::Integer { lower, upper, .. } = domain else {
                return Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::Expression,
                    locus,
                });
            };
            NativeExpression::Coerce {
                value: child(*value),
                lower: lower.clone(),
                upper: upper.clone(),
            }
        }
        NodeKind::Not(value) => NativeExpression::Not(child(*value)),
        NodeKind::Connective(connective, _, left, right) => match connective {
            filament_checked::node::Connective::And => {
                NativeExpression::And(child(*left), child(*right))
            }
            filament_checked::node::Connective::Or => {
                NativeExpression::Or(child(*left), child(*right))
            }
            filament_checked::node::Connective::Implies => {
                NativeExpression::Implies(child(*left), child(*right))
            }
        },
        NodeKind::Equality(operator, _, left, right) => match operator {
            EqualityOperator::Equal => NativeExpression::Equal(child(*left), child(*right)),
            EqualityOperator::NotEqual => NativeExpression::NotEqual(child(*left), child(*right)),
        },
        NodeKind::IeeeNumericEquality(left, right) => {
            NativeExpression::IeeeEqual(child(*left), child(*right))
        }
        NodeKind::Order(operator, kind, left, right)
            if *kind == filament_checked::node::OrderedKind::Integers =>
        {
            let left_index = child(*left);
            let right_index = child(*right);
            let folded =
                prior
                    .get(left_index)
                    .zip(prior.get(right_index))
                    .and_then(|(left, right)| {
                        fold_integer_interval_order(*operator, &left.domain, &right.domain)
                    });
            if let Some(value) = folded {
                NativeExpression::Literal(NativeLiteral::Boolean(value))
            } else {
                match operator {
                    OrderingOperator::Less => NativeExpression::Less(left_index, right_index),
                    OrderingOperator::LessOrEqual => {
                        NativeExpression::LessEqual(left_index, right_index)
                    }
                    OrderingOperator::Greater => NativeExpression::Greater(left_index, right_index),
                    OrderingOperator::GreaterOrEqual => {
                        NativeExpression::GreaterEqual(left_index, right_index)
                    }
                }
            }
        }
        _ => {
            return Err(NativeIrExportError::Unsupported {
                kind: NativeIrUnsupported::Expression,
                locus,
            });
        }
    })
}

/// Fold an integer comparison only when the two inclusive domains prove a
/// single result for every admitted value pair.
fn fold_integer_interval_order(
    operator: OrderingOperator,
    left: &NativeValueDomain,
    right: &NativeValueDomain,
) -> Option<bool> {
    let (
        NativeValueDomain::Integer {
            lower_value: left_lower,
            upper_value: left_upper,
            ..
        },
        NativeValueDomain::Integer {
            lower_value: right_lower,
            upper_value: right_upper,
            ..
        },
    ) = (left, right)
    else {
        return None;
    };

    match operator {
        OrderingOperator::Less if left_upper < right_lower => Some(true),
        OrderingOperator::Less if left_lower >= right_upper => Some(false),
        OrderingOperator::LessOrEqual if left_upper <= right_lower => Some(true),
        OrderingOperator::LessOrEqual if left_lower > right_upper => Some(false),
        OrderingOperator::Greater if left_lower > right_upper => Some(true),
        OrderingOperator::Greater if left_upper <= right_lower => Some(false),
        OrderingOperator::GreaterOrEqual if left_lower >= right_upper => Some(true),
        OrderingOperator::GreaterOrEqual if left_upper < right_lower => Some(false),
        _ => None,
    }
}

fn native_literal<E>(
    value: &Value,
    domain: &NativeValueDomain,
    reference_index: &mut impl FnMut(&filament_exact::ObjectReference) -> Option<u32>,
    integer_ordinal: &mut impl FnMut(
        &Integer,
        &Integer,
        &Integer,
    ) -> Result<Option<u64>, NativeIrExportError<E>>,
) -> Result<Option<NativeLiteral>, NativeIrExportError<E>> {
    let literal = match (value, domain) {
        (Value::Boolean(value), NativeValueDomain::Boolean) => NativeLiteral::Boolean(*value),
        (Value::Float(value), NativeValueDomain::Binary64)
            if value.width() == IeeeWidth::Binary64 =>
        {
            NativeLiteral::Binary64(value.bits())
        }
        (Value::Integer(value), NativeValueDomain::Integer { .. }) => {
            let NativeValueDomain::Integer {
                lower_value,
                upper_value,
                ..
            } = domain
            else {
                return Ok(None);
            };
            let Some(ordinal) = integer_ordinal(value, lower_value, upper_value)? else {
                return Ok(None);
            };
            NativeLiteral::Integer(ordinal)
        }
        (
            Value::Enum(value),
            NativeValueDomain::Enumeration {
                declaration,
                variants,
                ..
            },
        ) if value.variant().owner() == declaration
            && variants.get(value.rank() as usize) == Some(value.variant()) =>
        {
            NativeLiteral::EnumMember(value.rank())
        }
        (Value::Reference(value), NativeValueDomain::Reference { .. }) => {
            let Some(index) = reference_index(value) else {
                return Ok(None);
            };
            NativeLiteral::ObjectIdentity(index)
        }
        (Value::Option(value), NativeValueDomain::Optional { inner, .. }) => {
            match value.payload() {
                Some(payload) => {
                    let Some(payload) =
                        native_literal(payload, inner, reference_index, integer_ordinal)?
                    else {
                        return Ok(None);
                    };
                    NativeLiteral::Some(Box::new(payload))
                }
                None => NativeLiteral::None,
            }
        }
        _ => return Ok(None),
    };
    Ok(Some(literal))
}

/// Derive one fully finite scalar domain from checked type identity and the
/// fixed subject universe. An unbounded integer or unresolved reference is a
/// bound refusal; every other unsupported shape is an unsupported value.
pub(crate) fn native_value_domain_metered<E, M>(
    value_type: &ValueType,
    layout: &NativeStateLayout,
    integer_bound: &mut impl FnMut(&Integer) -> Result<(String, Arc<Integer>), NativeIrExportError<E>>,
    meter: &mut M,
) -> Result<NativeValueDomain, NativeDomainFailure<E>>
where
    M: FnMut() -> Result<(), E> + ?Sized,
{
    fn inner<E, M>(
        value_type: &ValueType,
        layout: &NativeStateLayout,
        depth: u8,
        integer_bound: &mut impl FnMut(
            &Integer,
        )
            -> Result<(String, Arc<Integer>), NativeIrExportError<E>>,
        meter: &mut M,
    ) -> Result<NativeValueDomain, NativeDomainFailure<E>>
    where
        M: FnMut() -> Result<(), E> + ?Sized,
    {
        Ok(match value_type {
            ValueType::Boolean => NativeValueDomain::Boolean,
            ValueType::Float(float) if float.width() == IeeeWidth::Binary64 => {
                NativeValueDomain::Binary64
            }
            ValueType::Float(_) => {
                return Err(NativeDomainFailure::Unsupported(
                    NativeIrUnsupported::Binary32,
                ));
            }
            ValueType::Int(interval) => {
                meter().map_err(|error| {
                    NativeDomainFailure::Export(NativeIrExportError::Meter(error))
                })?;
                let (lower, lower_value) =
                    integer_bound(interval.lower()).map_err(NativeDomainFailure::Export)?;
                meter().map_err(|error| {
                    NativeDomainFailure::Export(NativeIrExportError::Meter(error))
                })?;
                let (upper, upper_value) =
                    integer_bound(interval.upper()).map_err(NativeDomainFailure::Export)?;
                NativeValueDomain::Integer {
                    lower,
                    upper,
                    lower_value,
                    upper_value,
                }
            }
            ValueType::Integer => {
                return Err(NativeDomainFailure::Unsupported(
                    NativeIrUnsupported::RequiresExplicitBound,
                ));
            }
            ValueType::Enum(shape) => {
                let mut variants = Vec::new();
                for variant in shape.variants() {
                    meter().map_err(|error| {
                        NativeDomainFailure::Export(NativeIrExportError::Meter(error))
                    })?;
                    variants.push(variant.clone());
                }
                let Some(first) = variants.first() else {
                    return Err(NativeDomainFailure::Unsupported(
                        NativeIrUnsupported::ValueShape,
                    ));
                };
                NativeValueDomain::Enumeration {
                    declaration: first.owner().clone(),
                    variants,
                    ordered: shape.is_ordered(),
                }
            }
            ValueType::Reference(target) => {
                let mut identities = Vec::new();
                for reference in &layout.references {
                    if reference.reference.object_type() == target {
                        meter().map_err(|error| {
                            NativeDomainFailure::Export(NativeIrExportError::Meter(error))
                        })?;
                        identities.push(reference.clone());
                    }
                }
                if identities.is_empty() {
                    return Err(NativeDomainFailure::Unsupported(
                        NativeIrUnsupported::RequiresExplicitBound,
                    ));
                }
                NativeValueDomain::Reference {
                    target: target.clone(),
                    identities,
                }
            }
            ValueType::Option(payload) => {
                let Some(next_depth) = depth.checked_add(1) else {
                    return Err(NativeDomainFailure::Unsupported(
                        NativeIrUnsupported::ValueShape,
                    ));
                };
                if next_depth > 16 {
                    return Err(NativeDomainFailure::Unsupported(
                        NativeIrUnsupported::ValueShape,
                    ));
                }
                meter().map_err(|error| {
                    NativeDomainFailure::Export(NativeIrExportError::Meter(error))
                })?;
                NativeValueDomain::Optional {
                    inner: Box::new(inner(
                        payload.payload(),
                        layout,
                        next_depth,
                        integer_bound,
                        meter,
                    )?),
                    depth: next_depth,
                }
            }
            ValueType::Rational(_) => {
                return Err(NativeDomainFailure::Unsupported(
                    NativeIrUnsupported::Rational,
                ));
            }
            ValueType::Text(_) | ValueType::String | ValueType::Bytes => {
                return Err(NativeDomainFailure::Unsupported(NativeIrUnsupported::Text));
            }
            ValueType::Composite(_) => {
                return Err(NativeDomainFailure::Unsupported(
                    NativeIrUnsupported::CompositeValue,
                ));
            }
            ValueType::Collection(collection) => {
                return Err(NativeDomainFailure::Unsupported(match collection.kind() {
                    filament_exact::CollectionKind::Sequence => NativeIrUnsupported::Sequence,
                    filament_exact::CollectionKind::Set
                    | filament_exact::CollectionKind::Bag
                    | filament_exact::CollectionKind::OrderedSet => NativeIrUnsupported::Set,
                }));
            }
            ValueType::Map(_) => {
                return Err(NativeDomainFailure::Unsupported(NativeIrUnsupported::Map));
            }
            _ => {
                return Err(NativeDomainFailure::Unsupported(
                    NativeIrUnsupported::ValueShape,
                ));
            }
        })
    }
    inner(value_type, layout, 0, integer_bound, meter)
}

/// One operation's exact, finite transition contract.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeOperation {
    /// Checked operation declaration.
    pub declaration: DeclarationKey,
    /// Canonical source-visible operation spelling used by FR-120 anchors.
    pub operation_text: String,
    /// Receiver's effective object variant.
    pub receiver_variant: DeclarationKey,
    /// Parameters in checked declaration order.
    pub parameters: Vec<NativeParameter>,
    /// Ordered preconditions; all must hold before a candidate is enabled.
    pub preconditions: Vec<NativeClause>,
    /// Ordered postconditions over the candidate post-state.
    pub postconditions: Vec<NativeClause>,
    /// Ordered frame actions that define candidate post-state generation.
    /// The actions are emitted in checked frame order; repeated writes remain
    /// repeated and are not coalesced.
    pub frame: Vec<NativeFrameAction>,
    /// Whether this operation may produce multiple candidates from one
    /// receiver/parameter binding. The compiler preserves the candidate
    /// order represented by `candidate_order`.
    pub candidate_order: Vec<NativeCandidateStep>,
    /// Source locus of the checked operation declaration.
    pub locus: NativeSourceLocus,
}

/// One fixed-universe operation frame action.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeFrameAction {
    /// Enumerate and assign one field value at the selected object slot.
    WriteField {
        /// Fixed object identity ordinal or operation receiver/parameter slot.
        object: NativeFrameObject,
        /// Field index in the state layout.
        field: u32,
        /// Candidate-local finite value ordinal. Slots are assigned in the
        /// checked frame table; `FieldValues` determines active iteration
        /// order after membership choices.
        value_slot: u32,
    },
    /// Change presence of a fixed identity.
    SetPresence {
        /// Fixed object identity ordinal or operation receiver/parameter slot.
        object: NativeFrameObject,
        /// Whether the object is present in the candidate post-state.
        present: bool,
    },
    /// Set a created object's declared runtime variant.
    SetVariant {
        /// Fixed object identity ordinal or operation receiver/parameter slot.
        object: NativeFrameObject,
        /// Variant ordinal in the fixed object's checked layout.
        variant: u32,
    },
    /// Delete a selected object only when its runtime variant conforms to
    /// one of these checked type declarations.
    DeleteMatchingType {
        /// Fixed object identity ordinal or operation receiver/parameter slot.
        object: NativeFrameObject,
        /// Declared target types from the checked effect frame.
        types: Vec<DeclarationKey>,
        /// Whether a binding to this operation's receiver makes this identity
        /// deletable.
        receiver: bool,
        /// Parameter slots whose reference binding makes this identity
        /// deletable.
        arguments: Vec<u32>,
        /// Candidate-local inclusion bit in checked deletion order. A value
        /// of zero keeps the object; one deletes it when its active variant
        /// conforms to `types`.
        selection_slot: u32,
    },
    /// Enumerate an unused fixed identity and admitted variant for creation.
    Create {
        /// Population owning the fixed identity slots.
        population: DeclarationKey,
        /// Candidate local selecting the unused identity.
        object: u32,
        /// Candidate-local choice: zero means no creation; positive values
        /// select the corresponding entry in `variants`.
        choice_slot: u32,
        /// Admitted concrete variants in checked canonical order, each with
        /// its own field dimensions for newly created objects.
        variants: Vec<NativeCreateVariant>,
    },
}

/// One runtime variant that a fixed unused identity may receive.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeCreateVariant {
    /// Checked concrete object declaration.
    pub declaration: DeclarationKey,
    /// Every field on the new object, in effective field order.
    pub fields: Vec<NativeCreateField>,
}

/// One created-object field dimension in the transition frame.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeCreateField {
    /// Global field slot in the state layout.
    pub field: u32,
    /// Candidate-local finite value ordinal for this variant's field.
    pub value_slot: u32,
    /// Exact finite field domain.
    pub domain: NativeValueDomain,
    /// Whether absence is one admitted field value.
    pub optional: bool,
}

/// A candidate-generation step in checked execution order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeCandidateStep {
    /// Enumerate this finite parameter domain in its canonical order.
    Parameter(u32),
    /// Apply this ordered frame action index.
    Frame(u32),
    /// Enumerate all writable and newly created field dimensions in exact
    /// post-membership population/key/effective-field order.
    FieldValues,
    /// Evaluate one ordered clause at its specified transition phase.
    Clause {
        /// Which candidate phase owns the clause.
        phase: NativeClausePhase,
        /// Clause index in that phase's ordered clause list.
        index: u32,
    },
}

/// The observation phase for a compiled operation clause.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeClausePhase {
    /// Operation pre-state before frame candidate generation.
    Precondition,
    /// Candidate post-state after frame application.
    Postcondition,
    /// Candidate post-state invariant validation.
    Invariant,
}

/// How an operation frame selects one of the fixed object slots.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeFrameObject {
    /// Fixed identity ordinal.
    Fixed(u32),
    /// The receiver local slot.
    Receiver(u32),
    /// An operation parameter local slot.
    Parameter(u32),
}

/// Initial states supplied by the checked model or generated by its admitted
/// finite domain, both in the exact packed state encoding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeInitialStates {
    /// Keep EN-1's admitted initial stream and pack each root at the native
    /// provider boundary, preserving the exact generator and root ordering.
    ReferenceGenerator,
    /// Explicit model initial states in original order.
    Explicit(Vec<Vec<u8>>),
    /// Cartesian finite-domain initial generator in canonical layout order.
    DomainProduct,
}

/// Complete immutable input to native kernel preparation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeModelIr {
    /// Fixed identity and bit layout.
    pub layout: NativeStateLayout,
    /// Initial roots in exact model order.
    pub initial: NativeInitialStates,
    /// Every operation in canonical checked order.
    pub operations: Vec<NativeOperation>,
    /// All model invariants in canonical checked order.
    pub invariants: Vec<NativeClause>,
}

/// One explicit native write, retained even when its resulting value equals
/// the predecessor value. This is required to shadow only the written field's
/// original reference-origin evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeCandidateWrite {
    /// Fixed object identity in `NativeStateLayout::objects`.
    pub object: u32,
    /// Selected post-frame variant, including the choice for a created object.
    pub variant: u32,
    /// Global field slot in `NativeStateLayout`.
    pub field: u32,
}

/// A candidate row's canonical identity in the global successor stream.
///
/// Batch boundaries never reset or narrow this ordinal. Consumers must retain
/// the complete `u128` value when correlating prepared rows and replies.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct NativeRowOrdinal(pub u128);

/// Stable identity of one packed parent row inside an explicit parent range.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct NativeParentOrdinal(pub u128);

/// One packed parent row supplied to a bounded native search range.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativePackedParentRow {
    /// Global identity of this parent row in the caller's ordered stream.
    pub ordinal: NativeParentOrdinal,
    /// Canonical packed bytes from the admitted native layout.
    pub packed_state: Vec<u8>,
}

/// Ordered parent rows for a CPU-owned packed candidate range.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeParentRange {
    rows: Vec<NativePackedParentRow>,
}

impl NativeParentRange {
    /// Create a parent range with unique, strictly increasing global ordinals.
    pub fn new(rows: Vec<NativePackedParentRow>) -> Result<Self, NativeParentRangeError> {
        if rows
            .windows(2)
            .any(|pair| pair[0].ordinal >= pair[1].ordinal)
        {
            return Err(NativeParentRangeError::RowsNotStrictlyIncreasing);
        }
        Ok(Self { rows })
    }

    /// Packed parents in their canonical caller-owned order.
    #[must_use]
    pub fn rows(&self) -> &[NativePackedParentRow] {
        &self.rows
    }
}

/// Invalid shape of an explicit packed parent range.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeParentRangeError {
    /// Parent ordinals must be strictly increasing.
    RowsNotStrictlyIncreasing,
}

/// A bounded page size for a single traversal of the canonical candidate stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeCandidateRange {
    row_limit: std::num::NonZeroUsize,
}

impl NativeCandidateRange {
    /// Request at most `row_limit` rows per callback.
    #[must_use]
    pub const fn new(row_limit: std::num::NonZeroUsize) -> Self {
        Self { row_limit }
    }

    /// Maximum number of candidate rows returned.
    #[must_use]
    pub const fn row_limit(self) -> std::num::NonZeroUsize {
        self.row_limit
    }
}

/// Rank of one finite candidate dimension. This is an ordinal only; it is not
/// a carrier for the typed value represented by that ordinal. `Present` keeps
/// the full `u128` rank, including values above `u64::MAX`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeRank {
    /// The optional dimension has no value and therefore no rank.
    Absent,
    /// The dimension's full-width canonical rank.
    Present(u128),
}

/// Typed candidate value supplied to a prepared phase batch.
///
/// Integer values use canonical signed decimal text, preserving the complete
/// checked integer range. Binary64 values retain their exact IEEE bit pattern.
/// Boolean, bounded integer, declaration-order enum, canonical reference and
/// recursively optional values use their admitted exact representation in
/// every phase that consumes them. Binary64 is carried as an exact bit pattern
/// for packed field-value work and is consumed by expression phases only where
/// the existing checked native expression profile admits that operation.
/// Binary32, rational, text/bytes, composite, collection/map, dynamic-extent,
/// dynamic-call and probabilistic shapes remain typed refusals; this batch
/// contract does not widen native admission.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeFiniteValue {
    /// Boolean payload.
    Boolean(bool),
    /// Exact binary64 IEEE-754 payload bits.
    Binary64Bits(u64),
    /// Canonical signed decimal integer in its admitted finite domain.
    Integer(String),
    /// Declaration-order enum member ordinal.
    EnumerationOrdinal(u128),
    /// Canonical packed-layout reference identity ordinal.
    ReferenceOrdinal(u128),
    /// One explicit optional-presence layer.
    Optional(NativeOptionalValue),
}

/// One optional layer with presence represented independently of its payload.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeOptionalValue {
    /// Explicit null, distinct from a present option with no payload.
    Null,
    /// An option value is present with no inner payload.
    Absent,
    /// The payload is present and retains its own typed value and rank.
    Present(Box<NativeCandidateValue>),
}

/// One typed finite value and its independent canonical rank.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeCandidateValue {
    /// Full-width rank for this dimension, or `Absent` when no value exists.
    rank: NativeRank,
    /// Typed payload, with every optional layer represented explicitly.
    value: NativeFiniteValue,
}

/// A rank does not agree with its typed optional-presence payload.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeCandidateValueError;

impl NativeCandidateValue {
    /// Construct a finite value while enforcing optional rank/presence
    /// agreement. A nested optional payload carries its own independent rank.
    pub fn new(
        rank: NativeRank,
        value: NativeFiniteValue,
    ) -> Result<Self, NativeCandidateValueError> {
        if !Self::rank_presence_matches(rank, &value) {
            return Err(NativeCandidateValueError);
        }
        Ok(Self { rank, value })
    }

    fn rank_presence_matches(rank: NativeRank, value: &NativeFiniteValue) -> bool {
        match value {
            NativeFiniteValue::Optional(NativeOptionalValue::Null) => {
                matches!(rank, NativeRank::Present(0))
            }
            NativeFiniteValue::Optional(NativeOptionalValue::Absent) => {
                matches!(rank, NativeRank::Absent)
            }
            NativeFiniteValue::Optional(NativeOptionalValue::Present(inner)) => {
                matches!(rank, NativeRank::Present(_))
                    && Self::rank_presence_matches(inner.rank, &inner.value)
            }
            _ => matches!(rank, NativeRank::Present(_)),
        }
    }

    /// Full-width canonical rank, or `Absent` for an absent option.
    #[must_use]
    pub const fn rank(&self) -> NativeRank {
        self.rank
    }

    /// Typed payload with explicit presence at each option nesting level.
    #[must_use]
    pub const fn value(&self) -> &NativeFiniteValue {
        &self.value
    }
}

/// Candidate work represented by one prepared batch. These are provider
/// phases only and do not represent EN-1 search or settlement phases.
///
/// | Phase | Prepared work | Finite values |
/// | --- | --- | --- |
/// | `Precondition` | Already-bound operation row | Boolean, bounded integer, enum, reference, and optional values admitted by the existing expression profile; Binary64 only where that profile admits the expression |
/// | `FrameMembership` | CPU-selected fixed-universe membership choices | Boolean and canonical finite ranks with explicit optional presence; it does not widen Binary64 expression support |
/// | `FieldValues` | CPU-enumerated final field choices and packed bytes | Every admitted packed field domain, including exact Binary64 bits and recursively optional presence/payload |
/// | `Postcondition` | Prepared candidate post-state | Existing checked expression domains only; Binary64 only where currently admitted |
/// | `Invariant` | Prepared candidate post-state | Existing checked expression domains only; Binary64 only where currently admitted |
///
/// The native refusal vocabulary remains `NativeIrUnsupported`; the batch
/// interface does not admit a refused construct by representing it as bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeCandidatePhase {
    /// Evaluate checked preconditions for an already-bound operation row.
    Precondition,
    /// Check CPU-prepared frame membership and selection choices.
    FrameMembership,
    /// Check CPU-prepared final field values and their exact packed encoding.
    FieldValues,
    /// Evaluate checked postconditions over the prepared candidate state.
    Postcondition,
    /// Evaluate checked invariants over the prepared candidate state.
    Invariant,
}

/// A CPU-prepared candidate row for an optional phase verifier.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativePreparedCandidateRow {
    /// Parent row that owns this candidate occurrence.
    pub parent: NativeParentOrdinal,
    /// Global canonical successor ordinal, stable across all parents and pages.
    pub ordinal: NativeRowOrdinal,
    /// Operation index in the checked native model.
    pub operation: u32,
    /// Receiver identity ordinal in the shared packed layout.
    pub receiver: u32,
    /// Parameter values in checked declaration order.
    pub parameters: Vec<NativeCandidateValue>,
    /// Frame selections and field values in checked candidate order.
    pub frame_values: Vec<NativeCandidateValue>,
    /// Exact semantic slot for each `frame_values` entry. Verifiers must use
    /// these identities and the bound operation contract; vector position or
    /// length alone does not identify a frame action or field.
    pub frame_value_identities: Vec<NativeFrameValueIdentity>,
    /// Full-width finite ranks already bound by the CPU provider for the clause.
    pub bound_locals: Vec<u128>,
    /// Selected checked postcondition identity for clause verification.
    pub postcondition: Option<NativePostconditionIdentity>,
    /// Selected checked precondition identity for clause verification.
    pub precondition: Option<NativePreconditionIdentity>,
    /// Exact packed predecessor bytes owned and produced by the CPU path.
    pub predecessor_state: Vec<u8>,
    /// Exact packed candidate bytes when this phase has a post-state.
    pub candidate_state: Option<Vec<u8>>,
}

/// Semantic identity of a value prepared by a frame or field-value phase.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeFrameValueIdentity {
    /// Candidate selection value for a checked frame action.
    FrameAction {
        /// Index of the action in the bound operation's frame.
        action: u32,
    },
    /// Candidate value for one field of one fixed object slot.
    FieldValue {
        /// Object slot in the bound packed layout.
        object: u32,
        /// Field slot in the bound packed layout.
        field: u32,
    },
}

/// Stable identity of one checked operation postcondition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativePostconditionIdentity {
    /// Operation index in the checked native model.
    pub operation: u32,
    /// Postcondition index in that operation's checked clause order.
    pub index: u32,
}

/// Stable identity of one checked operation precondition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativePreconditionIdentity {
    /// Operation index in the checked native model.
    pub operation: u32,
    /// Precondition index in that operation's checked clause order.
    pub index: u32,
}

/// A bounded, ordered set of CPU-prepared candidate rows.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativePreparedCandidateBatch {
    phase: NativeCandidatePhase,
    row_limit: std::num::NonZeroUsize,
    rows: Vec<NativePreparedCandidateRow>,
    /// First ordinal omitted by this batch; `None` means the stream is complete.
    next_row: Option<NativeRowOrdinal>,
}

/// Invalid shape of a prepared batch or its verifier reply.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeCandidateBatchError {
    /// A row count exceeded the explicitly supplied batch limit.
    ExceedsRowLimit,
    /// Prepared row ordinals were not strictly increasing.
    RowsNotStrictlyIncreasing,
    /// One page contains rows belonging to different parents.
    ParentOrderMismatch,
    /// A continuation ordinal did not follow every row in this batch.
    ContinuationNotAfterRows,
    /// The verifier replied for a different candidate phase.
    PhaseMismatch,
    /// The verifier omitted one or more row outcomes.
    MissingOutcome,
    /// The verifier returned an outcome that has no input row.
    ExtraOutcome,
    /// An outcome did not echo the corresponding input ordinal in order.
    OrdinalMismatch,
    /// A stop did not echo an input row or the first omitted row ordinal.
    StopOrdinalMismatch,
    /// A postcondition batch row omitted its selected checked clause.
    MissingPostconditionIdentity,
    /// A non-postcondition row carried a postcondition identity.
    UnexpectedPostconditionIdentity,
    /// The row and selected postcondition named different operations.
    PostconditionOperationMismatch,
    /// A precondition row omitted its selected checked clause.
    MissingPreconditionIdentity,
    /// A non-precondition row carried a precondition identity.
    UnexpectedPreconditionIdentity,
    /// The row and selected precondition named different operations.
    PreconditionOperationMismatch,
    /// A postcondition row omitted its exact packed candidate state.
    MissingCandidateState,
}

/// The result of checking one prepared candidate row in a provider phase.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeCandidatePhaseDisposition {
    /// The row passed this phase check.
    Accepted,
    /// The row failed this phase check.
    Rejected,
}

/// One verifier result, correlated to its exact global row ordinal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeCandidatePhaseOutcome {
    /// The parent owning the input row.
    pub parent: NativeParentOrdinal,
    /// The input row this result answers.
    pub ordinal: NativeRowOrdinal,
    /// The candidate's disposition for this phase only.
    pub disposition: NativeCandidatePhaseDisposition,
}

/// Ordered reply from an optional prepared-candidate phase verifier.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeCandidatePhaseReply {
    /// The phase evaluated by this reply.
    pub phase: NativeCandidatePhase,
    /// One outcome per input row, in the exact input order.
    pub outcomes: Vec<NativeCandidatePhaseOutcome>,
}

/// Exact existing expansion failure with its originating candidate identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeCandidatePhaseStop {
    parent: Option<NativeParentOrdinal>,
    ordinal: NativeRowOrdinal,
    failure: crate::simulation::ExpansionFailure,
}

/// Operational failure from an optional candidate verifier.
///
/// CPU phase evaluation and enumeration report their own stops separately.
/// The provider payload type `E` does not change the classification.
#[implements("FR-1070-AC-16")]
#[derive(Debug)]
pub enum NativeCandidateVerifierError<E> {
    /// The optional provider could not return a result. The whole provider
    /// reply, including any partial outcomes, must be discarded. The caller
    /// must either rerun the complete same-input batch on the CPU or propagate
    /// this value as an operational provider failure, never as a model stop.
    Provider(E),
}

/// Immutable model, packed-layout, and operation context to which a verifier
/// instance is bound. Per-use program ids and staged-source digests belong in
/// the launch record and are intentionally absent from this reusable context.
#[derive(Clone, Debug)]
pub struct NativeCandidateVerifierBinding {
    model: std::sync::Arc<NativeModelIr>,
    layout: triomphe::Arc<NativePackedLayoutView>,
    operation: u32,
}

/// A checked verifier binding could not meter or attest its packed projection.
#[derive(Debug)]
pub enum NativeCandidateBindingProjectionError<E> {
    /// The caller's preparation meter stopped the projection preflight.
    Meter(E),
    /// The checked layout could not be retained because allocation failed.
    Allocation,
    /// The checked model or operation did not match the supplied identity.
    Binding(NativeCandidateBindingError),
}

fn binding_projection_error<E>(
    error: NativePackedLayoutProjectionError<E>,
) -> NativeCandidateBindingProjectionError<E> {
    match error {
        NativePackedLayoutProjectionError::Meter(error) => {
            NativeCandidateBindingProjectionError::Meter(error)
        }
        NativePackedLayoutProjectionError::Allocation
        | NativePackedLayoutProjectionError::Layout(NativePackedLayoutViewError::OwnerAllocation) => {
            NativeCandidateBindingProjectionError::Allocation
        }
        NativePackedLayoutProjectionError::SizeOverflow
        | NativePackedLayoutProjectionError::Layout(_) => {
            NativeCandidateBindingProjectionError::Binding(
                NativeCandidateBindingError::LayoutMismatch,
            )
        }
    }
}

/// A candidate batch did not match its verifier's bound model context.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeCandidateBindingError {
    /// The selected operation is not in the bound model.
    UnknownOperation,
    /// The supplied v1 descriptor differs from the checked model's layout.
    LayoutMismatch,
    /// The batch contains a row for another operation.
    OperationMismatch,
    /// A packed row has a length different from the bound layout.
    PackedRowLengthMismatch,
    /// Frame values and their semantic slot identities differ in count.
    FrameValueIdentityCountMismatch,
    /// A frame value identity is not declared by the bound operation.
    UnknownFrameValueIdentity,
    /// The checked frame names a receiver slot other than the single bound receiver.
    UnsupportedReceiverSlot,
    /// A row's receiver ordinal is outside the layout or has the wrong variant.
    InvalidReceiver,
    /// A parameter reference maps to multiple fixed object rows in this layout.
    AmbiguousParameterObject,
}

fn candidate_reference<'a>(
    domain: &'a NativeValueDomain,
    value: &'a NativeFiniteValue,
) -> Option<&'a NativeReferenceIdentity> {
    match (domain, value) {
        (
            NativeValueDomain::Reference { identities, .. },
            NativeFiniteValue::ReferenceOrdinal(ordinal),
        ) => usize::try_from(*ordinal)
            .ok()
            .and_then(|index| identities.get(index)),
        (
            NativeValueDomain::Optional { inner, .. },
            NativeFiniteValue::Optional(NativeOptionalValue::Present(payload)),
        ) => candidate_reference(inner, payload.value()),
        _ => None,
    }
}

impl NativeCandidateVerifierBinding {
    /// Meter and retain one checked layout projection for this binding.
    pub fn from_model_layout_metered<E>(
        model: std::sync::Arc<NativeModelIr>,
        operation: u32,
        visit: &mut impl FnMut() -> Result<(), E>,
        retain: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Self, NativeCandidateBindingProjectionError<E>> {
        let operation_index = usize::try_from(operation).map_err(|_| {
            NativeCandidateBindingProjectionError::Binding(
                NativeCandidateBindingError::UnknownOperation,
            )
        })?;
        if model.operations.get(operation_index).is_none() {
            return Err(NativeCandidateBindingProjectionError::Binding(
                NativeCandidateBindingError::UnknownOperation,
            ));
        }
        let layout = model
            .layout
            .packed_view_metered(visit, retain)
            .map_err(binding_projection_error)?;
        let layout = triomphe::Arc::try_new(layout)
            .map_err(|_| NativeCandidateBindingProjectionError::Allocation)?;
        Ok(Self {
            model,
            layout,
            operation,
        })
    }

    /// Meter the one checked-layout projection before attesting an owner view.
    pub fn new_metered<E>(
        model: std::sync::Arc<NativeModelIr>,
        layout: NativePackedLayoutView,
        operation: u32,
        visit: &mut impl FnMut() -> Result<(), E>,
        retain: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Self, NativeCandidateBindingProjectionError<E>> {
        let operation_index = usize::try_from(operation).map_err(|_| {
            NativeCandidateBindingProjectionError::Binding(
                NativeCandidateBindingError::UnknownOperation,
            )
        })?;
        if model.operations.get(operation_index).is_none() {
            return Err(NativeCandidateBindingProjectionError::Binding(
                NativeCandidateBindingError::UnknownOperation,
            ));
        }
        let checked = model
            .layout
            .packed_view_metered(visit, retain)
            .map_err(binding_projection_error)?;
        if checked != layout {
            return Err(NativeCandidateBindingProjectionError::Binding(
                NativeCandidateBindingError::LayoutMismatch,
            ));
        }
        let layout = triomphe::Arc::try_new(layout)
            .map_err(|_| NativeCandidateBindingProjectionError::Allocation)?;
        Ok(Self {
            model,
            layout,
            operation,
        })
    }

    /// Admit the cost of reusing this binding's retained projection under a
    /// new caller without allocating or cloning the immutable descriptor.
    #[implements("FR-1070-AC-16")]
    pub fn admit_reuse_metered<E>(
        &self,
        visit: &mut impl FnMut() -> Result<(), E>,
        retain: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<(), NativeCandidateBindingProjectionError<E>> {
        self.model
            .layout
            .admit_packed_view_metered(visit, retain)
            .map_err(binding_projection_error)
    }

    /// Derive an operation-specific binding from this already-metered shared
    /// model/layout projection without allocating or projecting the layout
    /// again.
    pub fn for_operation(&self, operation: u32) -> Result<Self, NativeCandidateBindingError> {
        if usize::try_from(operation)
            .ok()
            .and_then(|index| self.model.operations.get(index))
            .is_none()
        {
            return Err(NativeCandidateBindingError::UnknownOperation);
        }
        Ok(Self {
            model: std::sync::Arc::clone(&self.model),
            layout: triomphe::Arc::clone(&self.layout),
            operation,
        })
    }

    /// Exact format-v1 packed layout used to bind this verifier.
    #[must_use]
    pub fn layout(&self) -> &NativePackedLayoutView {
        self.layout.as_ref()
    }

    /// Whether this already-projected binding belongs to the exact checked
    /// model and operation. Call once at the provider-owned cursor boundary;
    /// callers can then cache the result instead of re-projecting per clause.
    #[must_use]
    pub fn attests_operation(&self, model: &NativeModelIr, operation: u32) -> bool {
        let Some(index) = usize::try_from(operation)
            .ok()
            .filter(|index| model.operations.get(*index).is_some())
        else {
            return false;
        };
        self.operation == operation
            && model.operations.get(index).is_some()
            && std::ptr::eq(self.model.as_ref(), model)
    }

    /// Bound immutable model.
    #[must_use]
    pub fn model(&self) -> &NativeModelIr {
        &self.model
    }

    /// Shared owner of the immutable model retained by this binding.
    #[must_use]
    pub fn model_arc(&self) -> &std::sync::Arc<NativeModelIr> {
        &self.model
    }

    /// Shared owner of the exact metered packed-layout projection.
    /// The return type is triomphe Arc to preserve fallible allocation at bind
    /// time; callers should use [`Self::layout`] when they only need a borrow.
    #[must_use]
    pub fn layout_arc(&self) -> &triomphe::Arc<NativePackedLayoutView> {
        &self.layout
    }

    /// Checked operation whose frame and clause slots define row semantics.
    #[must_use]
    pub fn operation(&self) -> &NativeOperation {
        &self.model.operations[self.operation as usize]
    }

    /// Checked operation index in the bound model.
    #[must_use]
    pub const fn operation_index(&self) -> u32 {
        self.operation
    }

    fn parameter_object(
        &self,
        row: &NativePreparedCandidateRow,
        slot: u32,
    ) -> Result<Option<u32>, NativeCandidateBindingError> {
        let (parameter_index, parameter) = self
            .operation()
            .parameters
            .iter()
            .enumerate()
            .find(|(_, parameter)| parameter.slot == slot)
            .ok_or(NativeCandidateBindingError::UnknownFrameValueIdentity)?;
        let Some(candidate) = row.parameters.get(parameter_index) else {
            return Ok(None);
        };
        let Some(reference) = candidate_reference(&parameter.domain, candidate.value()) else {
            return Ok(None);
        };
        let mut matches = self
            .model
            .layout
            .objects
            .iter()
            .enumerate()
            .filter(|(_, object)| object.contains_reference(reference));
        let Some((index, _)) = matches.next() else {
            return Ok(None);
        };
        if matches.next().is_some() {
            return Err(NativeCandidateBindingError::AmbiguousParameterObject);
        }
        Ok(u32::try_from(index).ok())
    }

    fn frame_object(
        &self,
        row: &NativePreparedCandidateRow,
        frame_object: &NativeFrameObject,
    ) -> Result<Option<u32>, NativeCandidateBindingError> {
        match *frame_object {
            NativeFrameObject::Fixed(object) => Ok(self
                .model
                .layout
                .objects
                .get(object as usize)
                .map(|_| object)),
            NativeFrameObject::Receiver(slot) => {
                if slot != 0 {
                    return Err(NativeCandidateBindingError::UnsupportedReceiverSlot);
                }
                let receiver_matches =
                    self.model
                        .layout
                        .objects
                        .get(row.receiver as usize)
                        .is_some_and(|object| {
                            object.variants.iter().any(|variant| {
                                variant.declaration == self.operation().receiver_variant
                            })
                        });
                Ok(receiver_matches.then_some(row.receiver))
            }
            NativeFrameObject::Parameter(slot) => self.parameter_object(row, slot),
        }
    }

    fn create_field_is_selected(
        &self,
        row: &NativePreparedCandidateRow,
        action_index: usize,
        object: u32,
        field: u32,
        created_object: u32,
        variants: &[NativeCreateVariant],
    ) -> bool {
        if object != created_object {
            return false;
        }
        let Ok(action) = u32::try_from(action_index) else {
            return false;
        };
        let mut selected = row
            .frame_value_identities
            .iter()
            .zip(&row.frame_values)
            .filter(|(identity, _)| **identity == NativeFrameValueIdentity::FrameAction { action });
        let Some((_, value)) = selected.next() else {
            return false;
        };
        if selected.next().is_some() {
            return false;
        }
        let NativeRank::Present(choice) = value.rank() else {
            return false;
        };
        let Some(variant_index) = choice
            .checked_sub(1)
            .and_then(|index| usize::try_from(index).ok())
        else {
            return false;
        };
        let Some(variant) = variants.get(variant_index) else {
            return false;
        };
        self.model
            .layout
            .objects
            .get(object as usize)
            .is_some_and(|layout_object| {
                layout_object
                    .variants
                    .iter()
                    .any(|layout_variant| layout_variant.declaration == variant.declaration)
                    && variant.fields.iter().any(|entry| entry.field == field)
            })
    }

    fn field_value_is_selected(
        &self,
        row: &NativePreparedCandidateRow,
        object: u32,
        field: u32,
    ) -> Result<bool, NativeCandidateBindingError> {
        for (action_index, action) in self.operation().frame.iter().enumerate() {
            match action {
                NativeFrameAction::WriteField {
                    object: frame_object,
                    field: action_field,
                    ..
                } if *action_field == field => {
                    if self.frame_object(row, frame_object)? == Some(object) {
                        return Ok(true);
                    }
                }
                NativeFrameAction::Create {
                    object: created_object,
                    variants,
                    ..
                } if self.create_field_is_selected(
                    row,
                    action_index,
                    object,
                    field,
                    *created_object,
                    variants,
                ) =>
                {
                    return Ok(true)
                }
                _ => {}
            }
        }
        Ok(false)
    }

    /// Validate row operation and packed-state context before verification.
    pub fn validate_batch(
        &self,
        batch: &NativePreparedCandidateBatch,
    ) -> Result<(), NativeCandidateBindingError> {
        let expected_len = self.layout.logical_byte_len;
        for row in batch.rows() {
            if row.operation != self.operation {
                return Err(NativeCandidateBindingError::OperationMismatch);
            }
            let receiver_matches = self
                .model
                .layout
                .objects
                .get(row.receiver as usize)
                .is_some_and(|object| {
                    object
                        .variants
                        .iter()
                        .any(|variant| variant.declaration == self.operation().receiver_variant)
                });
            if !receiver_matches {
                return Err(NativeCandidateBindingError::InvalidReceiver);
            }
            if row.predecessor_state.len() != expected_len
                || row
                    .candidate_state
                    .as_ref()
                    .is_some_and(|state| state.len() != expected_len)
            {
                return Err(NativeCandidateBindingError::PackedRowLengthMismatch);
            }
            if row.frame_values.len() != row.frame_value_identities.len() {
                return Err(NativeCandidateBindingError::FrameValueIdentityCountMismatch);
            }
            for identity in &row.frame_value_identities {
                let declared = match *identity {
                    NativeFrameValueIdentity::FrameAction { action } => {
                        self.operation().frame.get(action as usize).is_some()
                    }
                    NativeFrameValueIdentity::FieldValue { object, field } => {
                        self.field_value_is_selected(row, object, field)?
                    }
                };
                if !declared {
                    return Err(NativeCandidateBindingError::UnknownFrameValueIdentity);
                }
            }
        }
        Ok(())
    }
}

impl NativeCandidatePhaseStop {
    /// Attribute the existing typed expansion failure to a row in this batch
    /// or to its exact first omitted continuation ordinal.
    pub fn new(
        batch: &NativePreparedCandidateBatch,
        ordinal: NativeRowOrdinal,
        failure: crate::simulation::ExpansionFailure,
    ) -> Result<Self, NativeCandidateBatchError> {
        let row = batch.rows.iter().find(|row| row.ordinal == ordinal);
        let parent = match row {
            Some(row) => Some(row.parent),
            None if batch.next_row == Some(ordinal) => batch.rows.last().map(|row| row.parent),
            None => return Err(NativeCandidateBatchError::StopOrdinalMismatch),
        };
        Ok(Self {
            parent,
            ordinal,
            failure,
        })
    }

    /// Attribute an enumeration stop before a row could be prepared.
    #[must_use]
    pub fn enumeration_at(
        parent: NativeParentOrdinal,
        ordinal: NativeRowOrdinal,
        failure: crate::simulation::ExpansionFailure,
    ) -> Self {
        Self {
            parent: Some(parent),
            ordinal,
            failure,
        }
    }

    /// Parent that originated the stop when known.
    #[must_use]
    pub const fn parent(&self) -> Option<NativeParentOrdinal> {
        self.parent
    }

    /// Candidate row that originated this stop.
    #[must_use]
    pub const fn ordinal(&self) -> NativeRowOrdinal {
        self.ordinal
    }

    /// The exact existing EN-1 expansion failure and limit identity.
    #[must_use]
    pub const fn failure(&self) -> &crate::simulation::ExpansionFailure {
        &self.failure
    }
}

impl NativePreparedCandidateBatch {
    /// Construct an explicitly bounded batch without silently dropping rows.
    pub fn new(
        phase: NativeCandidatePhase,
        row_limit: std::num::NonZeroUsize,
        rows: Vec<NativePreparedCandidateRow>,
        next_row: Option<NativeRowOrdinal>,
    ) -> Result<Self, NativeCandidateBatchError> {
        if rows.len() > row_limit.get() {
            return Err(NativeCandidateBatchError::ExceedsRowLimit);
        }
        if rows.windows(2).any(|pair| pair[0].parent != pair[1].parent)
            || (rows.is_empty() && next_row.is_some())
        {
            return Err(NativeCandidateBatchError::ParentOrderMismatch);
        }
        if rows
            .windows(2)
            .any(|pair| pair[0].ordinal >= pair[1].ordinal)
        {
            return Err(NativeCandidateBatchError::RowsNotStrictlyIncreasing);
        }
        if next_row.is_some_and(|next| rows.last().is_some_and(|last| next <= last.ordinal)) {
            return Err(NativeCandidateBatchError::ContinuationNotAfterRows);
        }
        for row in &rows {
            match (phase, row.postcondition) {
                (NativeCandidatePhase::Postcondition, Some(identity))
                    if identity.operation == row.operation =>
                {
                    if row.candidate_state.is_none() {
                        return Err(NativeCandidateBatchError::MissingCandidateState);
                    }
                }
                (NativeCandidatePhase::Postcondition, Some(_)) => {
                    return Err(NativeCandidateBatchError::PostconditionOperationMismatch);
                }
                (NativeCandidatePhase::Postcondition, None) => {
                    return Err(NativeCandidateBatchError::MissingPostconditionIdentity);
                }
                (_, Some(_)) => {
                    return Err(NativeCandidateBatchError::UnexpectedPostconditionIdentity);
                }
                (_, None) => {}
            }
            match (phase, row.precondition) {
                (NativeCandidatePhase::Precondition, Some(identity))
                    if identity.operation == row.operation => {}
                (NativeCandidatePhase::Precondition, Some(_)) => {
                    return Err(NativeCandidateBatchError::PreconditionOperationMismatch);
                }
                (NativeCandidatePhase::Precondition, None) => {
                    return Err(NativeCandidateBatchError::MissingPreconditionIdentity);
                }
                (_, Some(_)) => {
                    return Err(NativeCandidateBatchError::UnexpectedPreconditionIdentity);
                }
                (_, None) => {}
            }
        }
        Ok(Self {
            phase,
            row_limit,
            rows,
            next_row,
        })
    }

    /// Candidate phase represented by this batch.
    #[must_use]
    pub const fn phase(&self) -> NativeCandidatePhase {
        self.phase
    }

    /// Explicit maximum number of rows this batch may contain.
    #[must_use]
    pub const fn row_limit(&self) -> usize {
        self.row_limit.get()
    }

    /// CPU-prepared rows in canonical global order.
    #[must_use]
    pub fn rows(&self) -> &[NativePreparedCandidateRow] {
        &self.rows
    }

    /// First omitted row ordinal, or `None` for a complete stream.
    #[must_use]
    pub const fn next_row(&self) -> Option<NativeRowOrdinal> {
        self.next_row
    }

    /// Whether this page explicitly omits a continuation of the candidate stream.
    #[must_use]
    pub const fn is_truncated(&self) -> bool {
        self.next_row.is_some()
    }

    /// Validate that a verifier returned exactly one ordered outcome per row.
    pub fn validate_reply(
        &self,
        reply: &NativeCandidatePhaseReply,
    ) -> Result<(), NativeCandidateBatchError> {
        if reply.phase != self.phase {
            return Err(NativeCandidateBatchError::PhaseMismatch);
        }
        if reply.outcomes.len() < self.rows.len() {
            return Err(NativeCandidateBatchError::MissingOutcome);
        }
        if reply.outcomes.len() > self.rows.len() {
            return Err(NativeCandidateBatchError::ExtraOutcome);
        }
        if self
            .rows
            .iter()
            .zip(&reply.outcomes)
            .any(|(row, outcome)| row.parent != outcome.parent || row.ordinal != outcome.ordinal)
        {
            return Err(NativeCandidateBatchError::OrdinalMismatch);
        }
        Ok(())
    }
}

/// One parent's bounded postcondition page in the live candidate stream.
/// The provider invokes the visitor again if it generates more rows.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativePostconditionBatch {
    batch: NativePreparedCandidateBatch,
}

impl NativePostconditionBatch {
    /// Construct an ordered, bounded postcondition batch with clause identity
    /// and candidate post-state checked on every row.
    pub fn new(
        row_limit: std::num::NonZeroUsize,
        rows: Vec<NativePreparedCandidateRow>,
    ) -> Result<Self, NativeCandidateBatchError> {
        Ok(Self {
            batch: NativePreparedCandidateBatch::new(
                NativeCandidatePhase::Postcondition,
                row_limit,
                rows,
                None,
            )?,
        })
    }

    /// Explicit maximum row count.
    #[must_use]
    pub const fn row_limit(&self) -> usize {
        self.batch.row_limit()
    }

    /// Rows in canonical occurrence order.
    #[must_use]
    pub fn rows(&self) -> &[NativePreparedCandidateRow] {
        self.batch.rows()
    }

    /// Attribute an existing typed stop to a row of this parent.
    pub fn stop_at(
        &self,
        ordinal: NativeRowOrdinal,
        failure: crate::simulation::ExpansionFailure,
    ) -> Result<NativeCandidatePhaseStop, NativeCandidateBatchError> {
        NativeCandidatePhaseStop::new(&self.batch, ordinal, failure)
    }

    /// Validate an ordered reply against this input batch.
    pub fn validate_reply(
        &self,
        reply: &NativeCandidatePhaseReply,
    ) -> Result<(), NativeCandidateBatchError> {
        self.batch.validate_reply(reply)
    }
}

/// Optional verifier for CPU-prepared candidate work.
///
/// Implementations may check only the named phase and must preserve the row
/// order and exact ordinals. They do not enumerate candidates, apply writes,
/// charge or settle work, materialize EN-1 results, or replay counterexamples.
/// The CPU path owns final successor results and any
/// [`NativeCandidatePhaseStop`]. Device unavailability, device-memory limits,
/// driver/device retirement, host allocation failure, and malformed provider
/// replies are operational failures.
/// On any provider failure the caller discards the whole batch reply and must
/// either run the complete same-input batch through the CPU phase evaluator or
/// propagate the provider failure outside the semantic model result. A
/// [`NativeCandidateBatchError`] from reply validation follows the same rule:
/// it is a provider protocol failure, not an EN-1 stop. The caller must not
/// trust partial outcomes or interpret Accepted/Rejected as a fallback.
pub trait NativeCandidatePhaseVerifier: Send + Sync {
    /// Provider-specific infrastructure error. `fsl-eval` does not define or
    /// depend on a GPU error vocabulary.
    type ProviderError;

    /// Exact model/layout/operation context used to construct this verifier.
    /// Implementations bind this once when created; they do not infer frame
    /// value meaning from the number or position of values in a row.
    fn binding(&self) -> &NativeCandidateVerifierBinding;

    /// Verify one bounded phase batch, returning one ordered outcome for each
    /// row using the same-input compiled predicate result. The caller validates
    /// the batch against `binding()` before invoking this method.
    fn verify(
        &self,
        batch: &NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeCandidateVerifierError<Self::ProviderError>>;
}

/// CPU-owned, single-row phase hook called immediately before a selected
/// precondition or postcondition clause is evaluated by the native CPU.
/// The provider remains authoritative for candidate enumeration, charging,
/// frame construction, writes, final disposition, settlement and replay.
/// A reply is checked against the exact same-input CPU clause result; provider
/// failures are operational and never become model stops.
///
/// A live cursor currently emits one row per clause. This preserves
/// candidate-major and clause-major stop order without lookahead.
pub trait NativeCandidatePhaseObserver {
    /// Reset per-cursor qualification state before candidate enumeration.
    fn begin_cursor(&mut self) {}

    /// Attest the exact checked model once when a retained cursor is created.
    /// The provider calls this lazily, only for a selected phase the observer
    /// actually handles. Implementations may cache the result for this cursor.
    fn bind_model(
        &mut self,
        _model: &NativeModelIr,
    ) -> Result<(), crate::simulation::model::NativeKernelProviderFailure> {
        Ok(())
    }

    /// Immutable model/layout/operation context bound to a candidate row.
    fn binding(&self, operation: u32) -> Option<&NativeCandidateVerifierBinding>;

    /// Whether this observer is qualified to evaluate the named phase for the
    /// operation. The CPU provider skips the callback when this returns false
    /// and evaluates the clause through its ordinary checked path.
    fn observes(&self, _operation: u32, _phase: NativeCandidatePhase) -> bool {
        true
    }

    /// Verify one pre-evaluation row. A provider failure remains a provider
    /// failure and must not be represented as a semantic stop.
    fn verify(
        &mut self,
        batch: &NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, crate::simulation::model::NativeKernelProviderFailure>;
}

/// Synchronously consume one bounded page before enumeration advances.
/// Visitor failures are operational. The CPU enumerator owns any semantic
/// stop in the candidate stream.
pub type NativePostconditionVisitor<'a, E> =
    dyn FnMut(&NativePostconditionBatch) -> Result<(), NativeCandidateVerifierError<E>> + 'a;

/// One invariant outcome in checked invariant order and fixed object order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeInvariantOutcome {
    /// Invariant index in `NativeModelIr::invariants`.
    pub invariant: u32,
    /// Object slot used as `self`, or `None` for a model invariant.
    pub object: Option<u32>,
    /// Whether the invariant evaluated to false.
    pub violated: bool,
}

/// A fully evaluated native successor candidate. The CPU kernel emits these
/// in reference frame/candidate order; the adapter materializes them without
/// invoking the reference operation interpreter.
#[derive(Debug)]
pub struct NativeCandidateResult {
    /// Operation index in `NativeModelIr::operations`.
    pub operation: u32,
    /// Checked source-visible operation spelling used by FR-120 anchors.
    pub operation_text: String,
    /// Canonical transition identity for the operation, receiver and ordered
    /// typed arguments, built under the request's FR-181 identity limits.
    pub transition: filament_semantic_value::model_transition::ModelTransition,
    /// Receiver's fixed identity ordinal.
    pub receiver: u32,
    /// Typed operation arguments in checked declaration order.
    pub arguments: Vec<Value>,
    /// Typed result value, when the checked operation returns one.
    pub result: Option<Value>,
    /// Exact packed post-state bytes.
    pub post_state: Vec<u8>,
    /// Every explicit field write in frame order, including equal writes.
    pub writes: Vec<NativeCandidateWrite>,
    /// Created object identities in frame order.
    pub created: Vec<u32>,
    /// Deleted object identities in frame order.
    pub deleted: Vec<u32>,
    /// Invariant outcomes evaluated by the compiled kernel.
    pub invariants: Vec<NativeInvariantOutcome>,
    /// Number of candidate/result charges already applied by the kernel.
    pub charged_candidates: u64,
}

#[cfg(test)]
mod packed_view_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1070-AC-1")]
    fn native_enum_literal_requires_the_exact_variant_at_its_rank() {
        let (bounds, storage) = crate::test_support::context();
        let declaration = crate::test_ids::node_key("Color");
        let variant = |case: &str| {
            VariantId::construct(declaration.clone(), case.into(), &bounds, &storage).unwrap()
        };
        let domain = NativeValueDomain::Enumeration {
            declaration: declaration.clone(),
            variants: vec![variant("Blue"), variant("Green")],
            ordered: false,
        };
        let export = |id, rank| {
            let value = Value::Enum(filament_exact::EnumMember::construct(id, rank));
            native_literal::<()>(
                &value,
                &domain,
                &mut |_| None,
                &mut |_, _, _| unreachable!(),
            )
            .unwrap()
        };
        assert_eq!(
            export(variant("Green"), 1),
            Some(NativeLiteral::EnumMember(1))
        );
        assert_eq!(export(variant("Green"), 0), None);
        assert_eq!(export(variant("Green"), 2), None);
        assert_eq!(export(crate::test_ids::variant_id("Other"), 1), None);
    }

    #[test]
    #[trace("FR-1070-AC-16")]
    fn packed_projection_allocation_failure_is_typed_for_verifier_bindings() {
        let error = binding_projection_error::<()>(NativePackedLayoutProjectionError::Allocation);
        assert!(matches!(
            error,
            NativeCandidateBindingProjectionError::Allocation
        ));
    }

    fn verifier_binding(
        model: std::sync::Arc<NativeModelIr>,
        layout: NativePackedLayoutView,
        operation: u32,
    ) -> NativeCandidateVerifierBinding {
        NativeCandidateVerifierBinding::new_metered(
            model,
            layout,
            operation,
            &mut || Ok::<(), std::convert::Infallible>(()),
            &mut |_| Ok::<(), std::convert::Infallible>(()),
        )
        .expect("model and exact v1 layout bind through the metered path")
    }

    #[test]
    fn binding_rejects_a_separately_admitted_equal_model() {
        let original = verifier_model(Vec::new());
        let equal = verifier_model(Vec::new());
        assert_eq!(original, equal);
        let layout = original.layout.packed_view().unwrap();
        let binding = verifier_binding(original.clone(), layout, 0);
        assert!(binding.attests_operation(&original, 0));
        assert!(!binding.attests_operation(&equal, 0));
    }

    #[test]
    fn binding_with_changed_operation_keeps_model_arc_but_fails_attestation() {
        let model = verifier_model(Vec::new());
        let layout = model
            .layout
            .packed_view()
            .expect("fixture layout dimensions fit");
        let binding = verifier_binding(model, layout, 0);
        let mut swapped = binding.clone();
        swapped.operation = 1;
        assert!(std::sync::Arc::ptr_eq(
            binding.model_arc(),
            swapped.model_arc()
        ));
        assert!(!swapped.attests_operation(binding.model(), 0));
    }

    fn declaration(node: &str) -> DeclarationKey {
        DeclarationKey {
            package: "test/native-packed-view".to_owned(),
            node: format!("ix://test/native-packed-view/{node}"),
        }
    }

    fn verifier_model(frame: Vec<NativeFrameAction>) -> std::sync::Arc<NativeModelIr> {
        let population = declaration("population");
        let object_type = declaration("object-type");
        let first_field = declaration("first-field");
        let second_field = declaration("second-field");
        let field = |index, declaration, bit_offset| NativeFieldLayout {
            index,
            owner: None,
            declaration,
            name: format!("field-{index}"),
            domain: NativeValueDomain::Boolean,
            optional: false,
            bit_offset,
            bit_width: 1,
        };
        let object = |key: &[u8], field| NativeObjectLayout {
            identity: NativeObjectIdentity {
                population: population.clone(),
                key: key.to_vec(),
                universe: None,
            },
            variants: vec![NativeVariantLayout {
                declaration: object_type.clone(),
                effective: None,
                conforms_to: vec![object_type.clone()],
                fields: vec![field],
            }],
            presence_bit: if key == b"a" { 0 } else { 3 },
            variant_bit: if key == b"a" { 1 } else { 4 },
            variant_width: 0,
        };
        let operation_declaration = declaration("operation");
        std::sync::Arc::new(NativeModelIr {
            layout: NativeStateLayout {
                objects: vec![
                    object(b"a", field(0, first_field, 2)),
                    object(b"b", field(1, second_field, 5)),
                ],
                references: Vec::new(),
                bit_len: 6,
            },
            initial: NativeInitialStates::ReferenceGenerator,
            operations: vec![NativeOperation {
                declaration: operation_declaration.clone(),
                operation_text: "step".to_owned(),
                receiver_variant: object_type,
                parameters: Vec::new(),
                preconditions: Vec::new(),
                postconditions: Vec::new(),
                frame,
                candidate_order: Vec::new(),
                locus: NativeSourceLocus {
                    declaration: operation_declaration.clone(),
                    node: NativeIrNodeIdentity::Declaration(operation_declaration),
                    artifact_id: None,
                    coordinates: None,
                },
            }],
            invariants: Vec::new(),
        })
    }

    fn verifier_batch(
        identities: Vec<NativeFrameValueIdentity>,
        frame_values: Vec<NativeCandidateValue>,
    ) -> NativePreparedCandidateBatch {
        NativePreparedCandidateBatch::new(
            NativeCandidatePhase::FieldValues,
            std::num::NonZeroUsize::new(1).expect("non-zero batch limit"),
            vec![NativePreparedCandidateRow {
                parent: NativeParentOrdinal(0),
                ordinal: NativeRowOrdinal(0),
                operation: 0,
                receiver: 0,
                parameters: Vec::new(),
                frame_values,
                frame_value_identities: identities,
                bound_locals: Vec::new(),
                postcondition: None,
                precondition: None,
                predecessor_state: vec![0],
                candidate_state: None,
            }],
            None,
        )
        .expect("one prepared frame row is structurally valid")
    }

    #[test]
    #[trace("FR-1070-AC-1", "FR-1070-AC-5")]
    fn native_profile_refuses_unwrap_with_its_original_locus() {
        let key = declaration("Counter/check");
        let locus = NativeSourceLocus {
            declaration: key.clone(),
            node: NativeIrNodeIdentity::Declaration(key),
            artifact_id: None,
            coordinates: None,
        };
        let result = validate_total_expression::<()>(
            &NativeExpression::Unwrap(0),
            &NativeValueDomain::Boolean,
            &[],
            &[],
            &locus,
        );
        assert!(matches!(result, Err(NativeIrExportError::Unsupported {
            kind: NativeIrUnsupported::Expression, locus: actual,
        }) if actual == locus));
    }

    #[test]
    #[trace("FR-1070-AC-1", "FR-1070-AC-5")]
    fn packed_view_exposes_row_codes_offsets_word_order_and_successor_order() {
        let population = declaration("counters");
        let object_type = declaration("Counter");
        let field_declaration = declaration("Counter/flag");
        let layout = NativeStateLayout {
            objects: vec![NativeObjectLayout {
                identity: NativeObjectIdentity {
                    population: population.clone(),
                    key: b"alpha".to_vec(),
                    universe: None,
                },
                variants: vec![NativeVariantLayout {
                    declaration: object_type.clone(),
                    effective: None,
                    conforms_to: vec![object_type.clone()],
                    fields: vec![NativeFieldLayout {
                        index: 0,
                        owner: None,
                        declaration: field_declaration.clone(),
                        name: "flag".to_owned(),
                        domain: NativeValueDomain::Optional {
                            inner: Box::new(NativeValueDomain::Boolean),
                            depth: 1,
                        },
                        optional: true,
                        bit_offset: 3,
                        bit_width: 3,
                    }],
                }],
                presence_bit: 0,
                variant_bit: 1,
                variant_width: 1,
            }],
            references: Vec::new(),
            bit_len: 6,
        };
        let view = layout.packed_view().expect("test layout dimensions fit");
        assert_eq!(view.format_version, 1);
        assert_eq!(view.bit_len, 6);
        assert_eq!(view.logical_byte_len, 1);
        assert_eq!(view.row_stride_bytes, 8);
        assert_eq!(view.trailing_byte_padding_bits, 2);
        assert_eq!(view.trailing_row_padding_bytes, 7);
        assert_eq!(view.byte_order, NativePackedByteOrder::LittleEndian);
        assert_eq!(
            view.bit_order,
            NativePackedBitOrder::LeastSignificantBitFirst
        );
        assert_eq!(view.word_width_bits, 64);
        assert_eq!(
            view.word_order,
            NativePackedWordOrder::LeastSignificantChunkFirst
        );
        assert_eq!(view.word_count, 1);
        assert_eq!(view.trailing_word_padding_bits, 58);
        assert_eq!(view.objects.len(), 1);
        assert_eq!(view.objects[0].identity.population, population);
        assert_eq!(view.objects[0].identity.key, b"alpha");
        let view_field = &view.objects[0].variants[0].fields[0];
        assert_eq!(view_field.declaration, field_declaration);
        assert_eq!((view_field.bit_offset, view_field.bit_width), (3, 3));
        assert_eq!(
            (view_field.value_bit_offset, view_field.value_bit_width),
            (4, 2)
        );
        assert!(view_field.optional);
        assert_eq!(
            view_field.finite_code,
            NativeFiniteCode::OptionalNullNoneSome {
                inner: triomphe::Arc::new(NativeFiniteCode::BooleanZeroOne),
            }
        );
        assert_eq!(
            view.successor_order,
            NativeSuccessorIdentityOrder {
                operations: NativeOperationIdentityOrder::DeclaringTypeThenNameBytes,
                receivers: NativeReceiverIdentityOrder::PopulationThenObjectKey,
                parameters: NativeParameterIdentityOrder::DeclarationOrderLastFastest,
                frame_candidates:
                    NativeFrameCandidateIdentityOrder::FrameMembershipThenFinalStateFieldsLastFastest,
                duplicates: NativeSuccessorDuplicatePolicy::PreserveOccurrences,
            }
        );
        let padded = view
            .pad_logical_row(&[0b0010_1101])
            .expect("logical bits fit and padding bytes are added");
        assert_eq!(padded, [0b0010_1101, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(view.validate_padded_row(&padded), Ok(()));
        assert_eq!(
            view.pad_logical_row(&[0b1100_0000]),
            Err(NativePackedRowError::NonzeroPadding)
        );
        let mut bad_row = padded;
        bad_row[7] = 1;
        assert_eq!(
            view.validate_padded_row(&bad_row),
            Err(NativePackedRowError::NonzeroPadding)
        );
    }

    #[test]
    fn candidate_batches_preserve_full_ordinals_and_reject_bad_replies() {
        let row = |ordinal| NativePreparedCandidateRow {
            parent: NativeParentOrdinal(0),
            ordinal: NativeRowOrdinal(ordinal),
            operation: 3,
            receiver: 8,
            parameters: vec![NativeCandidateValue::new(
                NativeRank::Present(u128::from(u64::MAX) + 1),
                NativeFiniteValue::Integer("18446744073709551616".to_owned()),
            )
            .expect("present integer rank carries an integer")],
            bound_locals: Vec::new(),
            postcondition: None,
            precondition: Some(NativePreconditionIdentity {
                operation: 3,
                index: 0,
            }),
            frame_values: vec![NativeCandidateValue::new(
                NativeRank::Absent,
                NativeFiniteValue::Optional(NativeOptionalValue::Absent),
            )
            .expect("absent rank carries absent optional presence")],
            frame_value_identities: vec![NativeFrameValueIdentity::FrameAction { action: 0 }],
            predecessor_state: vec![0x12],
            candidate_state: None,
        };
        let mut missing = row(0);
        missing.precondition = None;
        assert_eq!(
            NativePreparedCandidateBatch::new(
                NativeCandidatePhase::Precondition,
                std::num::NonZeroUsize::MIN,
                vec![missing],
                None,
            )
            .err(),
            Some(NativeCandidateBatchError::MissingPreconditionIdentity)
        );
        let batch = NativePreparedCandidateBatch::new(
            NativeCandidatePhase::Precondition,
            std::num::NonZeroUsize::new(2).expect("non-zero batch limit"),
            vec![
                row(u128::from(u64::MAX) + 10),
                row(u128::from(u64::MAX) + 11),
            ],
            Some(NativeRowOrdinal(u128::from(u64::MAX) + 12)),
        )
        .expect("ordered rows fit the explicit limit");
        assert_eq!(batch.row_limit(), 2);
        assert_eq!(batch.rows()[0].ordinal.0, u128::from(u64::MAX) + 10);
        assert_eq!(
            batch.next_row(),
            Some(NativeRowOrdinal(u128::from(u64::MAX) + 12))
        );
        assert_eq!(
            batch.validate_reply(&NativeCandidatePhaseReply {
                phase: NativeCandidatePhase::Precondition,
                outcomes: vec![
                    NativeCandidatePhaseOutcome {
                        parent: batch.rows()[0].parent,
                        ordinal: batch.rows()[0].ordinal,
                        disposition: NativeCandidatePhaseDisposition::Accepted,
                    },
                    NativeCandidatePhaseOutcome {
                        parent: batch.rows()[1].parent,
                        ordinal: batch.rows()[1].ordinal,
                        disposition: NativeCandidatePhaseDisposition::Rejected,
                    },
                ],
            }),
            Ok(())
        );
        let bad_reply = NativeCandidatePhaseReply {
            phase: NativeCandidatePhase::Precondition,
            outcomes: vec![
                NativeCandidatePhaseOutcome {
                    parent: batch.rows()[1].parent,
                    ordinal: batch.rows()[1].ordinal,
                    disposition: NativeCandidatePhaseDisposition::Accepted,
                },
                NativeCandidatePhaseOutcome {
                    parent: batch.rows()[0].parent,
                    ordinal: batch.rows()[0].ordinal,
                    disposition: NativeCandidatePhaseDisposition::Accepted,
                },
            ],
        };
        assert_eq!(
            batch.validate_reply(&bad_reply),
            Err(NativeCandidateBatchError::OrdinalMismatch)
        );
        let stop = NativeCandidatePhaseStop::new(
            &batch,
            batch.rows()[1].ordinal,
            crate::simulation::ExpansionFailure::allocation(42),
        )
        .expect("stop keeps its originating row ordinal");
        assert_eq!(stop.ordinal(), batch.rows()[1].ordinal);
        assert_eq!(
            stop.failure(),
            &crate::simulation::ExpansionFailure::allocation(42)
        );
        assert_eq!(
            NativeCandidatePhaseStop::new(
                &batch,
                NativeRowOrdinal(1),
                crate::simulation::ExpansionFailure::allocation(42),
            )
            .err(),
            Some(NativeCandidateBatchError::StopOrdinalMismatch)
        );
    }

    #[test]
    fn candidate_batches_refuse_over_limit_and_non_increasing_rows() {
        let row = |ordinal| NativePreparedCandidateRow {
            parent: NativeParentOrdinal(0),
            ordinal: NativeRowOrdinal(ordinal),
            operation: 0,
            receiver: 0,
            parameters: Vec::new(),
            bound_locals: Vec::new(),
            postcondition: None,
            precondition: None,
            frame_values: Vec::new(),
            frame_value_identities: Vec::new(),
            predecessor_state: Vec::new(),
            candidate_state: None,
        };
        let limit = std::num::NonZeroUsize::new(1).expect("non-zero batch limit");
        assert_eq!(
            NativePreparedCandidateBatch::new(
                NativeCandidatePhase::FieldValues,
                limit,
                vec![row(1), row(2)],
                None,
            )
            .err(),
            Some(NativeCandidateBatchError::ExceedsRowLimit)
        );
        assert_eq!(
            NativePreparedCandidateBatch::new(
                NativeCandidatePhase::FieldValues,
                std::num::NonZeroUsize::new(2).expect("non-zero batch limit"),
                vec![row(2), row(1)],
                None,
            )
            .err(),
            Some(NativeCandidateBatchError::RowsNotStrictlyIncreasing)
        );
    }

    #[test]
    fn candidate_values_keep_nested_presence_and_binary64_bits_exact() {
        let null = NativeCandidateValue::new(
            NativeRank::Present(0),
            NativeFiniteValue::Optional(NativeOptionalValue::Null),
        )
        .expect("Null has a typed zero-rank optional tag");
        assert_eq!(null.rank(), NativeRank::Present(0));
        assert!(matches!(
            null.value(),
            NativeFiniteValue::Optional(NativeOptionalValue::Null)
        ));

        let nested_none = NativeCandidateValue::new(
            NativeRank::Absent,
            NativeFiniteValue::Optional(NativeOptionalValue::Absent),
        )
        .expect("inner None has no rank");
        let outer_some_inner_none = NativeCandidateValue::new(
            NativeRank::Present(0),
            NativeFiniteValue::Optional(NativeOptionalValue::Present(Box::new(nested_none))),
        )
        .expect("outer Some has a rank independent of the inner None");
        assert_eq!(outer_some_inner_none.rank(), NativeRank::Present(0));
        assert!(matches!(
            outer_some_inner_none.value(),
            NativeFiniteValue::Optional(NativeOptionalValue::Present(inner))
                if inner.rank() == NativeRank::Absent
                    && matches!(inner.value(), NativeFiniteValue::Optional(NativeOptionalValue::Absent))
        ));

        let bits = 0x7ff8_1234_5678_9abc;
        let binary64 = NativeCandidateValue::new(
            NativeRank::Present(u128::from(bits)),
            NativeFiniteValue::Binary64Bits(bits),
        )
        .expect("Binary64 payload and its rank stay separately represented");
        assert_eq!(binary64.rank(), NativeRank::Present(u128::from(bits)));
        assert_eq!(binary64.value(), &NativeFiniteValue::Binary64Bits(bits));

        let nested_some_binary64 = NativeCandidateValue::new(
            NativeRank::Present(u128::MAX),
            NativeFiniteValue::Optional(NativeOptionalValue::Present(Box::new(
                NativeCandidateValue::new(
                    NativeRank::Present(u128::MAX - 1),
                    NativeFiniteValue::Optional(NativeOptionalValue::Present(Box::new(
                        NativeCandidateValue::new(
                            NativeRank::Present(7),
                            NativeFiniteValue::Binary64Bits(bits),
                        )
                        .expect("binary64 leaf has an independent present rank"),
                    ))),
                )
                .expect("middle optional layer is present"),
            ))),
        )
        .expect("outer optional layer is present");
        assert_eq!(nested_some_binary64.rank(), NativeRank::Present(u128::MAX));
        assert!(matches!(
            nested_some_binary64.value(),
            NativeFiniteValue::Optional(NativeOptionalValue::Present(middle))
                if middle.rank() == NativeRank::Present(u128::MAX - 1)
                    && matches!(middle.value(),
                        NativeFiniteValue::Optional(NativeOptionalValue::Present(leaf))
                            if leaf.rank() == NativeRank::Present(7)
                                && leaf.value() == &NativeFiniteValue::Binary64Bits(bits))
        ));

        let nested_none = NativeCandidateValue::new(
            NativeRank::Absent,
            NativeFiniteValue::Optional(NativeOptionalValue::Absent),
        )
        .expect("innermost None is absent");
        assert_eq!(
            NativeCandidateValue::new(
                NativeRank::Absent,
                NativeFiniteValue::Optional(NativeOptionalValue::Present(Box::new(nested_none))),
            )
            .err(),
            Some(NativeCandidateValueError),
            "present outer option cannot carry the absent outer rank"
        );

        assert_eq!(
            NativeCandidateValue::new(NativeRank::Absent, NativeFiniteValue::Boolean(true)).err(),
            Some(NativeCandidateValueError)
        );
        assert_eq!(
            NativeCandidateValue::new(
                NativeRank::Present(1),
                NativeFiniteValue::Optional(NativeOptionalValue::Absent),
            )
            .err(),
            Some(NativeCandidateValueError)
        );
    }

    #[test]
    fn packed_rows_share_logical_length_stride_and_zero_padding_contract() {
        let layout = NativeStateLayout {
            objects: Vec::new(),
            references: Vec::new(),
            bit_len: 74,
        }
        .packed_view()
        .expect("test layout dimensions fit");
        assert_eq!(layout.logical_byte_len, 10);
        assert_eq!(layout.row_stride_bytes, 16);
        assert_eq!(layout.trailing_byte_padding_bits, 6);
        assert_eq!(layout.trailing_row_padding_bytes, 6);
        let logical = [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01];
        let padded = layout
            .pad_logical_row(&logical)
            .expect("74 logical bits pad to two complete words");
        assert_eq!(&padded[..10], &logical);
        assert_eq!(&padded[10..], &[0; 6]);
        assert_eq!(layout.validate_padded_row(&padded), Ok(()));
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn public_packed_dimensions_reject_overflow_and_inconsistent_owner_metadata() {
        let layout = NativeStateLayout {
            objects: Vec::new(),
            references: Vec::new(),
            bit_len: usize::MAX,
        };
        assert_eq!(
            layout.packed_view().err(),
            Some(NativePackedLayoutViewError::InvalidDimensions)
        );

        let mut owner = super::super::packed::PackedLayoutView {
            bit_len: usize::MAX,
            byte_len: usize::MAX,
            word_width_bits: 64,
            word_count: usize::MAX,
            byte_order: super::super::packed::PackedByteOrder::LittleEndian,
            bit_order: super::super::packed::PackedBitOrder::LeastSignificantBitFirst,
            word_order: super::super::packed::PackedWordOrder::LeastSignificantChunkFirst,
            partial_word_padding: super::super::packed::PackedPadding::Zero,
            objects: Vec::new(),
        };
        assert_eq!(
            NativePackedLayoutView::from_packed_owner(&owner, &layout).err(),
            Some(NativePackedLayoutViewError::InvalidDimensions)
        );

        owner.bit_len = 1;
        owner.byte_len = 1;
        owner.word_count = 1;
        assert_eq!(
            NativePackedLayoutView::from_packed_owner(&owner, &layout).err(),
            Some(NativePackedLayoutViewError::InvalidDimensions)
        );

        let mut descriptor = NativeStateLayout {
            objects: Vec::new(),
            references: Vec::new(),
            bit_len: 1,
        }
        .packed_view()
        .expect("one-bit layout fits");
        descriptor.bit_len = usize::MAX;
        assert_eq!(
            descriptor.pad_logical_row(&[]),
            Err(NativePackedRowError::InvalidLayout)
        );
        assert_eq!(
            descriptor.validate_padded_row(&[]),
            Err(NativePackedRowError::InvalidLayout)
        );
    }

    #[test]
    fn binding_rejects_field_identity_outside_bound_write_frame() {
        let model = verifier_model(vec![NativeFrameAction::WriteField {
            object: NativeFrameObject::Fixed(0),
            field: 0,
            value_slot: 0,
        }]);
        let layout = model
            .layout
            .packed_view()
            .expect("fixture layout dimensions fit");
        let binding = verifier_binding(model, layout, 0);
        let value =
            NativeCandidateValue::new(NativeRank::Present(1), NativeFiniteValue::Boolean(true))
                .expect("present Boolean candidate");
        assert_eq!(
            binding.validate_batch(&verifier_batch(
                vec![NativeFrameValueIdentity::FieldValue {
                    object: 1,
                    field: 1,
                }],
                vec![value.clone()],
            )),
            Err(NativeCandidateBindingError::UnknownFrameValueIdentity)
        );
        assert_eq!(
            binding.validate_batch(&verifier_batch(
                vec![NativeFrameValueIdentity::FieldValue {
                    object: 0,
                    field: 0,
                }],
                vec![value],
            )),
            Ok(())
        );
    }

    #[test]
    fn binding_rejects_invalid_receiver_without_frame_values() {
        let model = verifier_model(Vec::new());
        let layout = model
            .layout
            .packed_view()
            .expect("fixture layout dimensions fit");
        let binding = verifier_binding(model, layout, 0);
        let batch = NativePreparedCandidateBatch::new(
            NativeCandidatePhase::Precondition,
            std::num::NonZeroUsize::new(1).expect("non-zero batch limit"),
            vec![NativePreparedCandidateRow {
                parent: NativeParentOrdinal(0),
                ordinal: NativeRowOrdinal(0),
                operation: 0,
                receiver: 2,
                parameters: Vec::new(),
                frame_values: Vec::new(),
                frame_value_identities: Vec::new(),
                bound_locals: Vec::new(),
                postcondition: None,
                precondition: Some(NativePreconditionIdentity {
                    operation: 0,
                    index: 0,
                }),
                predecessor_state: vec![0],
                candidate_state: None,
            }],
            None,
        )
        .expect("phase batch shape is valid");

        assert_eq!(
            binding.validate_batch(&batch),
            Err(NativeCandidateBindingError::InvalidReceiver)
        );
    }

    #[test]
    fn binding_checks_receiver_slot_and_created_variant_fields() {
        let receiver_model = verifier_model(vec![NativeFrameAction::WriteField {
            object: NativeFrameObject::Receiver(1),
            field: 0,
            value_slot: 0,
        }]);
        let receiver_layout = receiver_model
            .layout
            .packed_view()
            .expect("fixture layout dimensions fit");
        let receiver_binding = verifier_binding(receiver_model, receiver_layout, 0);
        let receiver_value =
            NativeCandidateValue::new(NativeRank::Present(1), NativeFiniteValue::Boolean(true))
                .expect("present Boolean candidate");
        assert_eq!(
            receiver_binding.validate_batch(&verifier_batch(
                vec![NativeFrameValueIdentity::FieldValue {
                    object: 0,
                    field: 0,
                }],
                vec![receiver_value],
            )),
            Err(NativeCandidateBindingError::UnsupportedReceiverSlot)
        );

        let created_variant = NativeCreateVariant {
            declaration: declaration("object-type"),
            fields: vec![NativeCreateField {
                field: 1,
                value_slot: 0,
                domain: NativeValueDomain::Boolean,
                optional: false,
            }],
        };
        let create_model = verifier_model(vec![NativeFrameAction::Create {
            population: declaration("population"),
            object: 1,
            choice_slot: 0,
            variants: vec![created_variant],
        }]);
        let create_layout = create_model
            .layout
            .packed_view()
            .expect("fixture layout dimensions fit");
        let create_binding = verifier_binding(create_model, create_layout, 0);
        let creation = NativeCandidateValue::new(
            NativeRank::Present(1),
            NativeFiniteValue::EnumerationOrdinal(0),
        )
        .expect("variant choice is present");
        let field =
            NativeCandidateValue::new(NativeRank::Present(0), NativeFiniteValue::Boolean(true))
                .expect("field value is present");
        assert_eq!(
            create_binding.validate_batch(&verifier_batch(
                vec![
                    NativeFrameValueIdentity::FrameAction { action: 0 },
                    NativeFrameValueIdentity::FieldValue {
                        object: 1,
                        field: 1,
                    },
                ],
                vec![creation, field],
            )),
            Ok(())
        );
    }
}
