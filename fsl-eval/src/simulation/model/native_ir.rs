// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable, checked finite-model input for the native EN-1 transition
//! compiler. This IR contains no source text and is built only from admitted
//! model owners.

use filament_checked::key::DeclarationKey;
use filament_checked::{CheckedBody, NodeChildIds, NodeKind};
use filament_exact::{IeeeWidth, Integer, NodeKey, OrderingOperator, Value, ValueType, VariantId};
use filament_semantic_value::declaration::EqualityOperator;
use filament_semantic_value::location::ExpressionLocation;
use fsl_foundation::SourceCoordinates;
use ix_trace_rs::implements;
use std::sync::Arc;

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
    /// effective variant. Each effective type has one checked universe. The
    /// slot's descriptor universe identifies its first layout variant only.
    #[must_use]
    pub fn contains_reference(&self, reference: &NativeReferenceIdentity) -> bool {
        self.identity.key == reference.reference.object().as_str().as_bytes()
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
    LogicalLength { expected: usize, actual: usize },
    /// Padded state bytes did not have the exact row stride declared by the view.
    RowStrideLength { expected: usize, actual: usize },
    /// A padding bit or byte was nonzero.
    NonzeroPadding,
}

impl NativePackedLayoutView {
    fn has_valid_row_dimensions(&self) -> bool {
        let logical_byte_len = self.bit_len / 8 + usize::from(self.bit_len % 8 != 0);
        let word_count = self.bit_len / 64 + usize::from(self.bit_len % 64 != 0);
        let row_stride_bytes = word_count * (64 / 8);
        self.logical_byte_len == logical_byte_len
            && self.word_count == word_count
            && self.row_stride_bytes == row_stride_bytes
            && self.trailing_byte_padding_bits == (8 - self.bit_len % 8) as u8 % 8
            && self.trailing_row_padding_bytes == row_stride_bytes - logical_byte_len
    }

    /// Copy one logical state row into its zero-padded fixed ABI stride.
    ///
    /// This performs only ABI padding; finite-value encoding remains owned by
    /// `NativeStateLayout` and its single CPU packer.
    pub fn pad_logical_row(&self, logical: &[u8]) -> Result<Vec<u8>, NativePackedRowError> {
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
        let mut padded = vec![0; self.row_stride_bytes];
        padded[..logical.len()].copy_from_slice(logical);
        Ok(padded)
    }

    /// Validate exact row stride and the zero-padding portion of one row.
    pub fn validate_padded_row(&self, row: &[u8]) -> Result<(), NativePackedRowError> {
        if !self.has_valid_row_dimensions() {
            return Err(NativePackedRowError::InvalidLayout);
        }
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
    /// Integer ordinal is the mathematical value minus `lower`.
    IntegerOffsetFromLower {
        /// Inclusive lower value and ordinal origin.
        lower: String,
        /// Inclusive upper value.
        upper: String,
    },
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
    /// `None = 0`; `Some(value) = 1 + inner_code(value)`.
    OptionalNoneThenPayloadPlusOne {
        /// Injective payload code.
        inner: Box<NativeFiniteCode>,
    },
}

impl NativeStateLayout {
    /// Project the evaluator-owned checked layout into the stable shared
    /// backend view. No packing or state bytes are generated here.
    #[must_use]
    pub fn packed_view(&self) -> NativePackedLayoutView {
        let logical_byte_len = self.bit_len / 8 + usize::from(self.bit_len % 8 != 0);
        let word_count = self.bit_len / 64 + usize::from(self.bit_len % 64 != 0);
        let row_stride_bytes = word_count * (64 / 8);
        let mut objects: Vec<NativePackedObjectRow> = self
            .objects
            .iter()
            .map(|object| NativePackedObjectRow {
                identity: object.identity.clone(),
                presence_bit_offset: object.presence_bit,
                variant_tag_bit_offset: object.variant_bit,
                variant_tag_bit_width: object.variant_width,
                variants: object
                    .variants
                    .iter()
                    .map(|variant| NativePackedVariantRow {
                        declaration: variant.declaration.clone(),
                        fields: variant
                            .fields
                            .iter()
                            .map(|field| NativePackedFieldCode {
                                index: field.index,
                                declaration: field.declaration.clone(),
                                bit_offset: field.bit_offset,
                                bit_width: field.bit_width,
                                value_bit_offset: field.bit_offset + usize::from(field.optional),
                                value_bit_width: field.bit_width - u8::from(field.optional),
                                optional: field.optional,
                                finite_code: finite_code(&field.domain),
                            })
                            .collect(),
                    })
                    .collect(),
            })
            .collect();
        objects.sort_by(|left: &NativePackedObjectRow, right| left.identity.cmp(&right.identity));
        NativePackedLayoutView {
            format_version: 1,
            bit_len: self.bit_len,
            logical_byte_len,
            row_stride_bytes,
            byte_order: NativePackedByteOrder::LittleEndian,
            bit_order: NativePackedBitOrder::LeastSignificantBitFirst,
            word_width_bits: 64,
            word_order: NativePackedWordOrder::LeastSignificantChunkFirst,
            word_count,
            trailing_word_padding_bits: u8::try_from((64 - self.bit_len % 64) % 64)
                .expect("word padding is below 64 bits"),
            trailing_byte_padding_bits: u8::try_from((8 - self.bit_len % 8) % 8)
                .expect("byte padding is below 8 bits"),
            trailing_row_padding_bytes: row_stride_bytes - logical_byte_len,
            objects,
            references: self.references.clone(),
            successor_order: NativeSuccessorIdentityOrder {
                operations: NativeOperationIdentityOrder::DeclaringTypeThenNameBytes,
                receivers: NativeReceiverIdentityOrder::PopulationThenObjectKey,
                parameters: NativeParameterIdentityOrder::DeclarationOrderLastFastest,
                frame_candidates:
                    NativeFrameCandidateIdentityOrder::FrameMembershipThenFinalStateFieldsLastFastest,
                duplicates: NativeSuccessorDuplicatePolicy::PreserveOccurrences,
            },
        }
    }
}

fn finite_code(domain: &NativeValueDomain) -> NativeFiniteCode {
    match domain {
        NativeValueDomain::Boolean => NativeFiniteCode::BooleanZeroOne,
        NativeValueDomain::Binary64 => NativeFiniteCode::Binary64BitPattern,
        NativeValueDomain::Integer { lower, upper, .. } => {
            NativeFiniteCode::IntegerOffsetFromLower {
                lower: lower.clone(),
                upper: upper.clone(),
            }
        }
        NativeValueDomain::Enumeration {
            declaration,
            variants,
            ..
        } => NativeFiniteCode::EnumerationOrdinal {
            declaration: declaration.clone(),
            variants: variants.clone(),
        },
        NativeValueDomain::Reference { target, identities } => NativeFiniteCode::ReferenceOrdinal {
            target: target.clone(),
            identities: identities.clone(),
        },
        NativeValueDomain::Optional { inner, .. } => {
            NativeFiniteCode::OptionalNoneThenPayloadPlusOne {
                inner: Box::new(finite_code(inner)),
            }
        }
    }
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
        name: String,
        identity: NodeKey,
        declaration: DeclarationKey,
        parameters: Vec<NativeParameter>,
        observation: NativeObservation,
        artifact_id: Option<String>,
        coordinates: Option<SourceCoordinates>,
        mut field_index: impl FnMut(&filament_semantic_value::declaration::FieldRef) -> Option<u32>,
        mut field_domain: impl FnMut(
            &filament_semantic_value::declaration::FieldRef,
        ) -> Option<NativeValueDomain>,
        mut reference_index: impl FnMut(&filament_exact::EffectiveId, &[u8]) -> Option<u32>,
        mut reference_value_index: impl FnMut(&filament_exact::ObjectReference) -> Option<u32>,
        mut value_domain: impl FnMut(&ValueType) -> Result<NativeValueDomain, NativeDomainFailure<E>>,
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
            checked_nodes.push(node);
            Ok(())
        })?;
        let kinds = checked_nodes
            .iter()
            .map(|node| node.kind())
            .collect::<Vec<_>>();
        let value_types = checked_nodes
            .iter()
            .map(|node| node.value_type())
            .collect::<Vec<_>>();
        let integer_literals = integer_literal_contexts(
            &kinds,
            &value_types,
            |child| child.index(),
            &mut field_domain,
        );
        let mut nodes = Vec::with_capacity(checked_nodes.len());
        for (index, node) in checked_nodes.into_iter().enumerate() {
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
            let domain = if integer_literals.folded_booleans[index].is_some() {
                NativeValueDomain::Boolean
            } else {
                let domain_result = match &integer_literals.domain_hints[index] {
                    Some(IntegerDomainHint::Packed(domain)) => Ok(domain.clone()),
                    Some(IntegerDomainHint::Checked(peer)) => value_domain(value_types[*peer]),
                    None => value_domain(node.value_type()),
                };
                match domain_result {
                    Ok(domain) => domain,
                    Err(NativeDomainFailure::Unsupported(kind)) => {
                        return Err(NativeIrExportError::Unsupported { kind, locus });
                    }
                    Err(NativeDomainFailure::Export(error)) => return Err(error),
                }
            };
            let expression = if let Some(value) = integer_literals.folded_booleans[index] {
                NativeExpression::Literal(NativeLiteral::Boolean(value))
            } else if integer_literals.folded_literal_placeholders[index] {
                folded_integer_placeholder(&domain, integer_ordinal)?
            } else {
                lower_expression(
                    node.kind(),
                    |id| id.index(),
                    &domain,
                    observation,
                    locus.clone(),
                    &mut field_index,
                    &mut reference_index,
                    &mut reference_value_index,
                    integer_ordinal,
                )?
            };
            nodes.push(NativeExpressionNode {
                expression,
                domain,
                locus,
            });
        }
        let root = body.root().id().index();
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
        artifact_id: Option<String>,
        coordinates: Option<SourceCoordinates>,
        mut field_index: impl FnMut(&filament_semantic_value::declaration::FieldRef) -> Option<u32>,
        mut field_domain: impl FnMut(
            &filament_semantic_value::declaration::FieldRef,
        ) -> Option<NativeValueDomain>,
        mut reference_index: impl FnMut(&filament_exact::EffectiveId, &[u8]) -> Option<u32>,
        mut reference_value_index: impl FnMut(&filament_exact::ObjectReference) -> Option<u32>,
        mut value_domain: impl FnMut(&ValueType) -> Result<NativeValueDomain, NativeDomainFailure<E>>,
        integer_ordinal: &mut impl FnMut(
            &Integer,
            &Integer,
            &Integer,
        ) -> Result<Option<u64>, NativeIrExportError<E>>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Self, NativeIrExportError<E>> {
        let kinds = projection
            .nodes
            .iter()
            .map(|projected| &projected.kind)
            .collect::<Vec<_>>();
        let value_types = (0..projection.nodes.len())
            .map(|index| {
                projection
                    .value_type(index)
                    .ok_or(NativeIrExportError::UnrepresentableLayout)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let integer_literals =
            integer_literal_contexts(&kinds, &value_types, |child| child, &mut field_domain);
        let mut nodes = Vec::with_capacity(projection.nodes.len());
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
            let domain = if integer_literals.folded_booleans[index].is_some() {
                NativeValueDomain::Boolean
            } else {
                let domain_result = match &integer_literals.domain_hints[index] {
                    Some(IntegerDomainHint::Packed(domain)) => Ok(domain.clone()),
                    Some(IntegerDomainHint::Checked(peer)) => value_domain(value_types[*peer]),
                    None => value_domain(checked_type),
                };
                match domain_result {
                    Ok(domain) => domain,
                    Err(NativeDomainFailure::Unsupported(kind)) => {
                        return Err(NativeIrExportError::Unsupported { kind, locus });
                    }
                    Err(NativeDomainFailure::Export(error)) => return Err(error),
                }
            };
            let expression = if let Some(value) = integer_literals.folded_booleans[index] {
                NativeExpression::Literal(NativeLiteral::Boolean(value))
            } else if integer_literals.folded_literal_placeholders[index] {
                folded_integer_placeholder(&domain, integer_ordinal)?
            } else {
                lower_expression(
                    &projected.kind,
                    |child| child,
                    &domain,
                    observation,
                    locus.clone(),
                    &mut field_index,
                    &mut reference_index,
                    &mut reference_value_index,
                    integer_ordinal,
                )?
            };
            nodes.push(NativeExpressionNode {
                expression,
                domain,
                locus,
            });
        }
        let root = projection.root();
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

/// Checked integer literal context retained before lowering the expression
/// arena. Out-of-range constants fold their sole comparison to a Boolean.
struct IntegerLiteralContexts {
    /// A checked bounded peer or packed field domain that contextualizes this
    /// node without widening general unbounded integer expressions.
    domain_hints: Vec<Option<IntegerDomainHint>>,
    folded_booleans: Vec<Option<bool>>,
    folded_literal_placeholders: Vec<bool>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum IntegerDomainHint {
    Checked(usize),
    Packed(NativeValueDomain),
}

/// Keep the unused literal node in the IR structurally valid after folding its
/// comparison. The ordinal for the inclusive lower endpoint is valid for every
/// bounded integer interval, even when the interval does not contain zero.
fn folded_integer_placeholder<E>(
    domain: &NativeValueDomain,
    integer_ordinal: &mut impl FnMut(
        &Integer,
        &Integer,
        &Integer,
    ) -> Result<Option<u64>, NativeIrExportError<E>>,
) -> Result<NativeExpression, NativeIrExportError<E>> {
    let NativeValueDomain::Integer {
        lower_value,
        upper_value,
        ..
    } = domain
    else {
        return Err(NativeIrExportError::UnrepresentableLayout);
    };
    let Some(ordinal) = integer_ordinal(lower_value, lower_value, upper_value)? else {
        return Err(NativeIrExportError::UnrepresentableLayout);
    };
    Ok(NativeExpression::Literal(NativeLiteral::Integer(ordinal)))
}

/// Reuse a bounded sibling's exact domain for finite integer literals and
/// fold out-of-range comparisons when the literal has no other use. Unbounded
/// nonliteral expressions and conflicting contexts keep their typed refusal.
fn integer_literal_contexts<Child: Copy>(
    kinds: &[&NodeKind<Child>],
    value_types: &[&ValueType],
    child_index: impl Fn(Child) -> usize,
    field_domain: &mut impl FnMut(
        &filament_semantic_value::declaration::FieldRef,
    ) -> Option<NativeValueDomain>,
) -> IntegerLiteralContexts {
    let mut domain_hints = vec![None; kinds.len()];
    let mut conflicts = vec![false; kinds.len()];
    let mut folded_booleans = vec![None; kinds.len()];
    let mut folded_literal_placeholders = vec![false; kinds.len()];
    let mut uses = vec![0_usize; kinds.len()];
    // A direct model field read can remain checked as unbounded Integer while
    // its admitted packed field has an exact finite domain. Retain that domain
    // only on the direct attribute and a direct Pre wrapper; do not infer
    // domains through general expressions.
    for index in 0..kinds.len() {
        if let NodeKind::Attribute { field, .. } = kinds[index] {
            if matches!(value_types[index], ValueType::Integer) {
                if let Some(domain @ NativeValueDomain::Integer { .. }) = field_domain(field) {
                    domain_hints[index] = Some(IntegerDomainHint::Packed(domain));
                }
            }
        }
    }
    for index in 0..kinds.len() {
        let NodeKind::Pre(child) = kinds[index] else {
            continue;
        };
        let child = child_index(*child);
        if !matches!(kinds.get(child), Some(NodeKind::Attribute { .. })) {
            continue;
        }
        if let Some(IntegerDomainHint::Packed(domain)) = domain_hints[child].clone() {
            if matches!(value_types[index], ValueType::Integer) {
                domain_hints[index] = Some(IntegerDomainHint::Packed(domain));
            }
        } else if matches!(value_types.get(child).copied(), Some(ValueType::Int(_))) {
            domain_hints[index] = Some(IntegerDomainHint::Checked(child));
        }
    }
    for &kind in kinds {
        for child in NodeChildIds::new(kind) {
            if let Some(count) = uses.get_mut(child_index(child)) {
                *count = count.saturating_add(1);
            }
        }
    }

    for (parent, kind) in kinds.iter().enumerate() {
        match kind {
            NodeKind::Equality(operator, _, left, right) => {
                consider_integer_literal_comparison(
                    parent,
                    child_index(*left),
                    child_index(*right),
                    true,
                    Some(*operator),
                    None,
                    kinds,
                    value_types,
                    &uses,
                    &mut domain_hints,
                    &mut conflicts,
                    &mut folded_booleans,
                    &mut folded_literal_placeholders,
                );
                consider_integer_literal_comparison(
                    parent,
                    child_index(*right),
                    child_index(*left),
                    false,
                    Some(*operator),
                    None,
                    kinds,
                    value_types,
                    &uses,
                    &mut domain_hints,
                    &mut conflicts,
                    &mut folded_booleans,
                    &mut folded_literal_placeholders,
                );
            }
            NodeKind::Order(
                operator,
                filament_checked::node::OrderedKind::Integers,
                left,
                right,
            ) => {
                consider_integer_literal_comparison(
                    parent,
                    child_index(*left),
                    child_index(*right),
                    true,
                    None,
                    Some(*operator),
                    kinds,
                    value_types,
                    &uses,
                    &mut domain_hints,
                    &mut conflicts,
                    &mut folded_booleans,
                    &mut folded_literal_placeholders,
                );
                consider_integer_literal_comparison(
                    parent,
                    child_index(*right),
                    child_index(*left),
                    false,
                    None,
                    Some(*operator),
                    kinds,
                    value_types,
                    &uses,
                    &mut domain_hints,
                    &mut conflicts,
                    &mut folded_booleans,
                    &mut folded_literal_placeholders,
                );
            }
            _ => {}
        }
    }
    IntegerLiteralContexts {
        domain_hints,
        folded_booleans,
        folded_literal_placeholders,
    }
}

/// A `Pre` node keeps a finite interval only for a direct checked model field
/// read. Do not infer a field domain through local, coercion or other
/// expression nodes, even if one happens to carry a bounded result type.
#[allow(clippy::too_many_arguments)]
fn consider_integer_literal_comparison<Child: Copy>(
    parent: usize,
    literal_index: usize,
    peer_index: usize,
    literal_on_left: bool,
    equality: Option<EqualityOperator>,
    ordering: Option<OrderingOperator>,
    kinds: &[&NodeKind<Child>],
    value_types: &[&ValueType],
    uses: &[usize],
    domain_hints: &mut [Option<IntegerDomainHint>],
    conflicts: &mut [bool],
    folded_booleans: &mut [Option<bool>],
    folded_literal_placeholders: &mut [bool],
) {
    let Some(NodeKind::Literal(literal)) = kinds.get(literal_index).copied() else {
        return;
    };
    let Value::Integer(literal) = &literal.0 else {
        return;
    };
    if !matches!(
        value_types.get(literal_index).copied(),
        Some(ValueType::Integer)
    ) {
        return;
    }
    let Some(peer_domain) = (match value_types.get(peer_index).copied() {
        Some(ValueType::Int(_)) => Some(IntegerDomainHint::Checked(peer_index)),
        Some(ValueType::Integer) => domain_hints[peer_index].clone(),
        _ => None,
    }) else {
        return;
    };
    let Some((lower, upper)) = integer_interval_for_hint(&peer_domain, value_types) else {
        return;
    };
    if conflicts[literal_index] {
        return;
    }
    match domain_hints.get(literal_index).and_then(Option::as_ref) {
        Some(previous) if previous != &peer_domain => {
            domain_hints[literal_index] = None;
            conflicts[literal_index] = true;
            return;
        }
        Some(_) => {}
        None => domain_hints[literal_index] = Some(peer_domain.clone()),
    }

    let below = literal < lower;
    let above = literal > upper;
    if !below && !above {
        return;
    }
    if uses[literal_index] != 1 {
        domain_hints[literal_index] = None;
        conflicts[literal_index] = true;
        return;
    }
    let result = if let Some(operator) = equality {
        match operator {
            EqualityOperator::Equal => false,
            EqualityOperator::NotEqual => true,
        }
    } else {
        let operator = ordering.expect("one comparison operator is present");
        let peer_value = if below { lower } else { upper };
        let (left, right) = if literal_on_left {
            (literal, peer_value)
        } else {
            (peer_value, literal)
        };
        let ordering = left.cmp(right);
        match operator {
            OrderingOperator::Less => ordering.is_lt(),
            OrderingOperator::LessOrEqual => !ordering.is_gt(),
            OrderingOperator::Greater => ordering.is_gt(),
            OrderingOperator::GreaterOrEqual => !ordering.is_lt(),
        }
    };
    folded_booleans[parent] = Some(result);
    folded_literal_placeholders[literal_index] = true;
}

fn integer_interval_for_hint<'a>(
    hint: &'a IntegerDomainHint,
    value_types: &'a [&ValueType],
) -> Option<(&'a Integer, &'a Integer)> {
    match hint {
        IntegerDomainHint::Checked(index) => {
            let ValueType::Int(interval) = value_types.get(*index).copied()? else {
                return None;
            };
            Some((interval.lower(), interval.upper()))
        }
        IntegerDomainHint::Packed(NativeValueDomain::Integer {
            lower_value,
            upper_value,
            ..
        }) => Some((lower_value, upper_value)),
        IntegerDomainHint::Packed(_) => None,
    }
}

fn lower_expression<E, Child: Copy>(
    kind: &NodeKind<Child>,
    child: impl Fn(Child) -> usize,
    domain: &NativeValueDomain,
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
        NodeKind::Present(value) => NativeExpression::Present(child(*value)),
        NodeKind::Value(value) => NativeExpression::Unwrap(child(*value)),
        NodeKind::Pre(value) => NativeExpression::Pre(child(*value)),
        NodeKind::OptionSome(value) => NativeExpression::Some(child(*value)),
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
            match operator {
                OrderingOperator::Less => NativeExpression::Less(child(*left), child(*right)),
                OrderingOperator::LessOrEqual => {
                    NativeExpression::LessEqual(child(*left), child(*right))
                }
                OrderingOperator::Greater => NativeExpression::Greater(child(*left), child(*right)),
                OrderingOperator::GreaterOrEqual => {
                    NativeExpression::GreaterEqual(child(*left), child(*right))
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
        (Value::Enum(value), NativeValueDomain::Enumeration { variants, .. })
            if (value.rank() as usize) < variants.len() =>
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
pub(crate) fn native_value_domain<E>(
    value_type: &ValueType,
    layout: &NativeStateLayout,
    integer_bound: &mut impl FnMut(&Integer) -> Result<(String, Arc<Integer>), NativeIrExportError<E>>,
) -> Result<NativeValueDomain, NativeDomainFailure<E>> {
    fn inner<E>(
        value_type: &ValueType,
        layout: &NativeStateLayout,
        depth: u8,
        integer_bound: &mut impl FnMut(
            &Integer,
        )
            -> Result<(String, Arc<Integer>), NativeIrExportError<E>>,
    ) -> Result<NativeValueDomain, NativeDomainFailure<E>> {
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
                let (lower, lower_value) =
                    integer_bound(interval.lower()).map_err(NativeDomainFailure::Export)?;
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
                let variants = shape.variants().cloned().collect::<Vec<_>>();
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
                let identities = layout
                    .references
                    .iter()
                    .filter(|reference| reference.reference.object_type() == target)
                    .cloned()
                    .collect::<Vec<_>>();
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
                NativeValueDomain::Optional {
                    inner: Box::new(inner(payload.payload(), layout, next_depth, integer_bound)?),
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
    inner(value_type, layout, 0, integer_bound)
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
    /// No payload is present at this nesting level.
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
    /// Construct a finite value while enforcing outer optional rank/presence
    /// agreement. A nested optional payload carries its own independent rank.
    pub fn new(
        rank: NativeRank,
        value: NativeFiniteValue,
    ) -> Result<Self, NativeCandidateValueError> {
        let absent_payload = matches!(
            &value,
            NativeFiniteValue::Optional(NativeOptionalValue::Absent)
        );
        if matches!(rank, NativeRank::Absent) != absent_payload {
            return Err(NativeCandidateValueError);
        }
        Ok(Self { rank, value })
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
    /// Canonical row ordinal within this parent, stable across all its pages.
    pub ordinal: NativeRowOrdinal,
    /// Operation index in the checked native model.
    pub operation: u32,
    /// Receiver identity ordinal in the shared packed layout.
    pub receiver: u32,
    /// Parameter values in checked declaration order.
    pub parameters: Vec<NativeCandidateValue>,
    /// Frame selections and field values in checked candidate order.
    pub frame_values: Vec<NativeCandidateValue>,
    /// Full-width finite ranks already bound by the CPU provider for the clause.
    pub bound_locals: Vec<u128>,
    /// Selected checked postcondition identity for clause verification.
    pub postcondition: Option<NativePostconditionIdentity>,
    /// Exact packed predecessor bytes owned and produced by the CPU path.
    pub predecessor_state: Vec<u8>,
    /// Exact packed candidate bytes when this phase has a post-state.
    pub candidate_state: Option<Vec<u8>>,
}

/// Stable identity of one checked operation postcondition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativePostconditionIdentity {
    /// Operation index in the checked native model.
    pub operation: u32,
    /// Postcondition index in that operation's checked clause order.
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
    /// Parent ordinals in returned rows moved backwards.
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
    expansion_ordinal: Option<super::native_expansion::NativeExpansionOrdinal>,
    failure: crate::simulation::ExpansionFailure,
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
            expansion_ordinal: None,
            failure,
        })
    }

    /// Attribute an enumeration stop before a row could be prepared.
    #[must_use]
    pub fn enumeration(
        parent: NativeParentOrdinal,
        ordinal: NativeRowOrdinal,
        stop: super::native_expansion::NativeExpansionStop,
    ) -> Self {
        Self {
            parent: Some(parent),
            ordinal,
            expansion_ordinal: Some(stop.ordinal),
            failure: stop.failure,
        }
    }

    /// Parent that originated the stop when known.
    #[must_use]
    pub const fn parent(&self) -> Option<NativeParentOrdinal> {
        self.parent
    }

    /// Exact native expansion charge position, for provider enumeration stops.
    #[must_use]
    pub const fn expansion_ordinal(
        &self,
    ) -> Option<super::native_expansion::NativeExpansionOrdinal> {
        self.expansion_ordinal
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
        if rows
            .windows(2)
            .any(|pair| pair[0].ordinal >= pair[1].ordinal)
        {
            return Err(NativeCandidateBatchError::RowsNotStrictlyIncreasing);
        }
        if rows.windows(2).any(|pair| pair[0].parent > pair[1].parent) {
            return Err(NativeCandidateBatchError::ParentOrderMismatch);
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

/// Explicitly postcondition-only bounded candidate batch.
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
        next_row: Option<NativeRowOrdinal>,
    ) -> Result<Self, NativeCandidateBatchError> {
        Ok(Self {
            batch: NativePreparedCandidateBatch::new(
                NativeCandidatePhase::Postcondition,
                row_limit,
                rows,
                next_row,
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

    /// Exact first omitted occurrence ordinal, or `None` for a complete stream.
    #[must_use]
    pub const fn next_row(&self) -> Option<NativeRowOrdinal> {
        self.batch.next_row()
    }

    /// Attribute an existing typed stop to an input row or exact continuation.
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
/// Their phase reply is a verification result; the CPU path remains the
/// authority for final successor results. A stop echoes its originating row
/// ordinal and wraps the existing exact expansion failure identity unchanged.
pub trait NativeCandidatePhaseVerifier: Send + Sync {
    /// Verify one bounded postcondition batch, returning one ordered outcome
    /// for each row using the same-input compiled predicate result.
    fn verify(
        &self,
        batch: &NativePostconditionBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeCandidatePhaseStop>;
}

/// Synchronously consume one bounded page before the provider advances any further.
pub type NativePostconditionVisitor<'a> =
    dyn FnMut(&NativePostconditionBatch) -> Result<(), NativeCandidatePhaseStop> + 'a;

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
    mod shared_native_packed_layout_abi {
        include!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../tests/support/native_packed_layout_abi.rs"
        ));
    }

    fn declaration(node: &str) -> DeclarationKey {
        DeclarationKey {
            package: "test/native-packed-view".to_owned(),
            node: format!("ix://test/native-packed-view/{node}"),
        }
    }

    #[test]
    fn folded_literal_placeholder_uses_negative_interval_lower_ordinal() {
        let lower = Arc::new(Integer::from(-2_i64));
        let upper = Arc::new(Integer::from(-1_i64));
        let domain = NativeValueDomain::Integer {
            lower: "-2".to_owned(),
            upper: "-1".to_owned(),
            lower_value: lower.clone(),
            upper_value: upper.clone(),
        };
        let mut ordinal = |value: &Integer, min: &Integer, max: &Integer| {
            Ok::<_, NativeIrExportError<()>>((value >= min && value <= max).then_some(0))
        };

        assert_eq!(
            folded_integer_placeholder(&domain, &mut ordinal).expect("lower is in-domain"),
            NativeExpression::Literal(NativeLiteral::Integer(0)),
        );
    }

    #[test]
    fn pre_of_non_field_expression_does_not_inherit_a_finite_domain() {
        let local = NodeKind::<usize>::Local(0);
        let pre = NodeKind::<usize>::Pre(0);
        let kinds = [&local, &pre];
        let value_types = [&ValueType::Integer, &ValueType::Integer];
        let mut field_domain = |_: &filament_semantic_value::declaration::FieldRef| None;

        assert_eq!(
            integer_literal_contexts(
                &kinds,
                &value_types,
                |child: usize| child,
                &mut field_domain,
            )
            .domain_hints[1],
            None
        );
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
        let view = layout.packed_view();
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
            NativeFiniteCode::OptionalNoneThenPayloadPlusOne {
                inner: Box::new(NativeFiniteCode::BooleanZeroOne),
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
            frame_values: vec![NativeCandidateValue::new(
                NativeRank::Absent,
                NativeFiniteValue::Optional(NativeOptionalValue::Absent),
            )
            .expect("absent rank carries absent optional presence")],
            predecessor_state: vec![0x12],
            candidate_state: None,
        };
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
            frame_values: Vec::new(),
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
        .packed_view();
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

    #[test]
    fn shared_cross_word_fixture_preserves_fields_rows_and_ordinals() {
        use shared_native_packed_layout_abi::FieldDomain;

        let fixture = shared_native_packed_layout_abi::fixture();
        let crossing = fixture
            .fields
            .iter()
            .find(|field| field.name == "cross_word")
            .expect("fixture includes the crossing field");
        assert_eq!((crossing.bit_offset, crossing.bit_width), (62, 12));
        assert!(crossing.bit_offset % 64 + usize::from(crossing.bit_width) > 64);
        assert_eq!(fixture.fields[0].domain, FieldDomain::OptionalBoolean);
        assert_eq!(fixture.fields[1].domain, FieldDomain::OptionalReference);
        let layout = NativeStateLayout {
            objects: Vec::new(),
            references: Vec::new(),
            bit_len: fixture.bit_len,
        }
        .packed_view();
        assert_eq!((layout.logical_byte_len, layout.row_stride_bytes), (10, 16));
        assert_eq!(
            fixture
                .successors
                .iter()
                .map(|row| row.ordinal)
                .collect::<Vec<_>>(),
            vec![17_u128, 29_u128]
        );
        for row in &fixture.successors {
            assert_eq!(row.logical_state.len(), layout.logical_byte_len);
            let padded = layout
                .pad_logical_row(&row.logical_state)
                .expect("shared row follows the logical byte length and padding contract");
            assert_eq!(padded.len(), layout.row_stride_bytes);
            assert_eq!(&padded[layout.logical_byte_len..], &[0; 6]);
            layout
                .validate_padded_row(&padded)
                .expect("every stride padding byte is zero");
        }
    }
}
