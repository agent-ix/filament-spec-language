// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101 typed packed model-state representation.

use std::collections::BTreeMap;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::{
    evaluate_integer_arithmetic, Bounds, EffectiveId, EnumMember, IeeeValue, IeeeWidth, Integer,
    IntegerArithmetic, ObjectReference, OptionValue, Outcome, Stop, StorageBox, StorageBudget,
    Value, ValueType,
};
use fsl_semantics::model::state::{ModelState, StateField, StateObject, StatePopulation};
use ix_trace_rs::implements;

use super::{ModelSimState, ModelStateProvenance};

/// One immutable layout for the finite scalar state fields of a checked model.
///
/// Populations whose key universe is not finite, types with values this layout
/// cannot encode, and states containing relationship extents use canonical
/// key bytes as their fallback representation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedLayout {
    populations: Vec<PackedPopulation>,
    bit_len: usize,
}

/// A packed model state. The byte slice is the canonical little-endian packed
/// representation: fields are written least-significant bit first and unused
/// bits in the final byte are zero.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedModelState(Vec<u8>);

/// Read-only layout metadata for consumers that need to interpret packed
/// states without rebuilding the checked model's packer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedLayoutView {
    /// Number of meaningful bits in each packed state.
    pub bit_len: usize,
    /// Number of bytes in each packed state, including final-byte padding.
    pub byte_len: usize,
    /// Packed words are 64 bits wide.
    pub word_width_bits: u8,
    /// Number of 64-bit words needed to hold the logical state.
    pub word_count: usize,
    /// Bytes are encoded least-significant byte first.
    pub byte_order: PackedByteOrder,
    /// Bits within each byte are encoded least-significant bit first.
    pub bit_order: PackedBitOrder,
    /// Bits are grouped into 64-bit words from least-significant to most.
    pub word_order: PackedWordOrder,
    /// The final word is zero-padded when `bit_len` is not a multiple of 64.
    pub partial_word_padding: PackedPadding,
    /// Objects in the exact order used by the packer.
    pub objects: Vec<PackedObjectView>,
}

/// Byte ordering of the canonical packed state byte stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackedByteOrder {
    /// Byte zero carries the least-significant packed bits.
    LittleEndian,
}

/// Bit ordering within each packed state byte.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackedBitOrder {
    /// The least-significant bit of each byte is the earlier packed bit.
    LeastSignificantBitFirst,
}

/// Ordering of fixed-width words in the packed state stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackedWordOrder {
    /// Word zero contains packed bits zero through 63, then later ranges follow.
    LeastSignificantChunkFirst,
}

/// Policy for bits left unused in the final packed word.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackedPadding {
    /// Unused bits are always zero.
    Zero,
}

/// One object row in a [`PackedLayoutView`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedObjectView {
    /// Population declaration owning this fixed object row.
    pub population: DeclarationKey,
    /// Canonical object key in the population.
    pub key: String,
    /// Offset of the object's runtime membership bit.
    pub presence_bit_offset: usize,
    /// Offset of the runtime variant tag.
    pub type_tag_bit_offset: usize,
    /// Width of the runtime variant tag in bits.
    pub type_tag_width: u8,
    /// Offset of the variant payload area.
    pub payload_bit_offset: usize,
    /// Width of the largest variant payload area.
    pub payload_bit_width: usize,
    /// Variants in the exact order used by the packer.
    pub variants: Vec<PackedVariantView>,
}

/// One variant row in a [`PackedLayoutView`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedVariantView {
    /// Checked variant declaration identity.
    pub identity: DeclarationKey,
    /// Fields in the exact order used by the packer.
    pub fields: Vec<PackedFieldView>,
}

/// One field's fixed packed range and finite value code.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedFieldView {
    /// Checked field declaration identity.
    pub identity: DeclarationKey,
    /// Offset of the field's optional-presence tag or value within the state.
    pub bit_offset: usize,
    /// Number of bits in the full field region, including optional presence.
    pub bit_width: usize,
    /// Whether the field has a separate presence bit before its value code.
    pub optional: bool,
    /// Injective finite code for the field payload.
    pub code: PackedValueCode,
}

/// Finite value-code family used by one packed field payload.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PackedValueCode {
    /// Boolean values are encoded as zero and one.
    Boolean,
    /// Binary64 values retain their exact 64-bit representation.
    Binary64,
    /// Bounded integers are encoded as an offset from the bound model's lower value.
    Integer {
        /// Number of bits used by the integer offset.
        width: u8,
    },
    /// Enumerations are encoded by checked declaration ordinal.
    Enum {
        /// Checked enumeration declaration.
        declaration: filament_exact::NodeKey,
        /// Enumerators in checked declaration order.
        variants: Vec<filament_exact::VariantId>,
        /// Whether declaration order defines ordering semantics.
        ordered: bool,
        /// Number of bits used by the enumeration ordinal.
        width: u8,
    },
    /// References are encoded by ordinal in a canonical identity list.
    Reference {
        /// Declared target identity.
        target: EffectiveId,
        /// Valid reference identities in canonical order.
        references: Vec<ObjectReference>,
        /// Number of bits used by the reference ordinal.
        width: u8,
    },
    /// Optional values reserve a tag followed by the full payload code.
    Option {
        /// Finite code for the optional payload.
        payload: Box<PackedValueCode>,
    },
}

impl PackedModelState {
    /// Wrap bytes supplied by a native provider for owner-checked decoding.
    pub(super) fn from_native_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }

    /// Borrow the canonical packed bytes. Their logical length is supplied by
    /// [`PackedLayoutView::bit_len`]; bytes use least-significant-bit-first
    /// order, with zero padding in the last byte.
    pub fn bytes(&self) -> &[u8] {
        &self.0
    }
}

/// A packed model payload with the provenance needed to restore its simulator
/// state exactly.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedModelSnapshot {
    layout: Arc<PackedLayout>,
    state: PackedModelState,
    provenance: ModelStateProvenance,
}

/// Canonical-byte fallback retained when the checked model has no finite
/// packed layout or a particular state falls outside that layout.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CanonicalModelSnapshot {
    key: Vec<u8>,
    provenance: ModelStateProvenance,
}

impl CanonicalModelSnapshot {
    pub(crate) fn new(key: Vec<u8>, provenance: ModelStateProvenance) -> Self {
        Self { key, provenance }
    }

    pub(crate) fn key(&self) -> &[u8] {
        &self.key
    }

    pub(crate) fn provenance(&self) -> &ModelStateProvenance {
        &self.provenance
    }
}

impl PackedModelSnapshot {
    pub(crate) fn pack(
        layout: Arc<PackedLayout>,
        state: &ModelSimState,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        Ok(layout
            .pack(state.state(), bounds, storage)?
            .map(|packed| Self {
                state: packed,
                layout,
                provenance: state.provenance().clone(),
            }))
    }

    pub(crate) fn unpack(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ModelSimState>, Stop> {
        Ok(self
            .layout
            .unpack(&self.state, bounds, storage)?
            .map(|state| ModelSimState::from_packed_parts(state, self.provenance.clone())))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PackedPopulation {
    key: DeclarationKey,
    objects: Vec<PackedObject>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PackedObject {
    key: String,
    variants: Vec<PackedObjectType>,
    type_bits: u8,
    payload_bits: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PackedObjectType {
    identity: DeclarationKey,
    fields: Vec<PackedField>,
    bit_len: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PackedField {
    key: DeclarationKey,
    optional: bool,
    value: PackedValueType,
}

pub(crate) enum PackedLayoutBuildError<E> {
    Meter(E),
    Model(Stop),
}

impl PackedField {
    fn bit_len(&self) -> Option<usize> {
        self.value
            .bit_len()?
            .checked_add(usize::from(self.optional))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum PackedValueType {
    Boolean,
    Binary64,
    Integer {
        lower: StorageBox<Integer>,
        upper: StorageBox<Integer>,
        bits: u8,
    },
    Enum {
        declaration: filament_exact::NodeKey,
        variants: Vec<filament_exact::VariantId>,
        ordered: bool,
        bits: u8,
    },
    Reference {
        target: EffectiveId,
        references: Vec<ObjectReference>,
        bits: u8,
    },
    Option {
        payload: Box<PackedValueType>,
        payload_type: StorageBox<ValueType>,
    },
}

impl PackedLayout {
    /// Return the authoritative field offsets and finite codes for this
    /// layout, preserving the packer's object, variant, and field order.
    pub fn view(&self) -> PackedLayoutView {
        match self.view_metered(&mut || Ok::<(), std::convert::Infallible>(())) {
            Ok(view) => view,
            Err(PackedLayoutBuildError::Meter(never)) => match never {},
            Err(PackedLayoutBuildError::Model(_)) => unreachable!("view has no model failure path"),
        }
    }

    pub(crate) fn view_metered<E>(
        &self,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<PackedLayoutView, PackedLayoutBuildError<E>> {
        let mut objects = Vec::new();
        let mut object_offset = 0usize;
        for population in &self.populations {
            meter().map_err(PackedLayoutBuildError::Meter)?;
            for object in &population.objects {
                meter().map_err(PackedLayoutBuildError::Meter)?;
                let presence_bit_offset = object_offset;
                let type_tag_bit_offset = presence_bit_offset + 1;
                let payload_bit_offset = type_tag_bit_offset + usize::from(object.type_bits);
                let mut variants = Vec::with_capacity(object.variants.len());
                for variant in &object.variants {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    let mut field_offset = payload_bit_offset;
                    let mut fields = Vec::with_capacity(variant.fields.len());
                    for field in &variant.fields {
                        meter().map_err(PackedLayoutBuildError::Meter)?;
                        let bit_width = field.bit_len().expect("validated packed field");
                        fields.push(PackedFieldView {
                            identity: field.key.clone(),
                            bit_offset: field_offset,
                            bit_width,
                            optional: field.optional,
                            code: field.value.view_code_metered(meter)?,
                        });
                        field_offset += bit_width;
                    }
                    variants.push(PackedVariantView {
                        identity: variant.identity.clone(),
                        fields,
                    });
                }
                objects.push(PackedObjectView {
                    population: population.key.clone(),
                    key: object.key.clone(),
                    presence_bit_offset,
                    type_tag_bit_offset,
                    type_tag_width: object.type_bits,
                    payload_bit_offset,
                    payload_bit_width: object.payload_bits,
                    variants,
                });
                object_offset = payload_bit_offset + object.payload_bits;
            }
        }
        Ok(PackedLayoutView {
            bit_len: self.bit_len,
            byte_len: self.bit_len.div_ceil(8),
            word_width_bits: 64,
            word_count: self.bit_len.div_ceil(64),
            byte_order: PackedByteOrder::LittleEndian,
            bit_order: PackedBitOrder::LeastSignificantBitFirst,
            word_order: PackedWordOrder::LeastSignificantChunkFirst,
            partial_word_padding: PackedPadding::Zero,
            objects,
        })
    }

    /// Project the exact packer layout into the shared native v1 descriptor.
    /// The projection reads this layout's metadata and does not re-pack state.
    pub fn native_view(
        &self,
        checked_layout: &super::native_ir::NativeStateLayout,
    ) -> Result<
        super::native_ir::NativePackedLayoutView,
        super::native_ir::NativePackedLayoutViewError,
    > {
        super::native_ir::NativePackedLayoutView::from_packed_owner(&self.view(), checked_layout)
    }

    /// Return the exact finite domains retained by this packer, once per
    /// checked field declaration. Integer text and copies use the caller's
    /// owner budgets; enum/reference list items are charged before cloning.
    pub(crate) fn native_domains<E>(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<
        BTreeMap<DeclarationKey, super::native_ir::NativeValueDomain>,
        PackedLayoutBuildError<E>,
    > {
        let mut domains = BTreeMap::new();
        for population in &self.populations {
            for object in &population.objects {
                for variant in &object.variants {
                    for field in &variant.fields {
                        if domains.contains_key(&field.key) {
                            continue;
                        }
                        meter().map_err(PackedLayoutBuildError::Meter)?;
                        let domain = field.value.native_domain(bounds, storage, 0, meter)?;
                        domains.insert(field.key.clone(), domain);
                    }
                }
            }
        }
        Ok(domains)
    }

    /// Derive the fixed layout from checked population and field declarations;
    /// `None` when they have no finite packed form.
    ///
    /// # Errors
    ///
    /// The kernel stop of copying a declared bound or payload type.
    #[implements("FR-101-AC-21")]
    pub(crate) fn new(
        populations: &[StatePopulation],
        universes: &BTreeMap<DeclarationKey, Vec<String>>,
        fields: &BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
        binary64: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        match Self::build(
            populations,
            universes,
            fields,
            references,
            binary64,
            bounds,
            storage,
            &mut || Ok::<(), std::convert::Infallible>(()),
        ) {
            Ok(layout) => Ok(layout),
            Err(PackedLayoutBuildError::Model(stop)) => Err(stop),
            Err(PackedLayoutBuildError::Meter(never)) => match never {},
        }
    }

    fn build<E>(
        populations: &[StatePopulation],
        universes: &BTreeMap<DeclarationKey, Vec<String>>,
        fields: &BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
        binary64: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<Self>, PackedLayoutBuildError<E>> {
        for values in references.values() {
            for _ in values {
                meter().map_err(PackedLayoutBuildError::Meter)?;
            }
        }
        let mut packed_populations = Vec::with_capacity(populations.len());
        let mut bit_len = 0usize;
        for population in populations {
            meter().map_err(PackedLayoutBuildError::Meter)?;
            let Some(object_keys) = universes.get(&population.key) else {
                return Ok(None);
            };
            for _ in object_keys {
                meter().map_err(PackedLayoutBuildError::Meter)?;
            }
            let mut object_keys = object_keys.iter().collect::<Vec<_>>();
            object_keys.sort_unstable();
            let mut objects = Vec::with_capacity(object_keys.len());
            for object_key in object_keys {
                meter().map_err(PackedLayoutBuildError::Meter)?;
                let mut variants = Vec::with_capacity(population.member_types.len());
                for type_identity in &population.member_types {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    let Some(declared) = fields.get(type_identity) else {
                        return Ok(None);
                    };
                    let mut packed_fields = Vec::with_capacity(declared.len());
                    let mut variant_bits = 0usize;
                    for field in declared.iter() {
                        meter().map_err(PackedLayoutBuildError::Meter)?;
                        let Some(value) = PackedValueType::new_metered(
                            &field.value_type,
                            references,
                            binary64,
                            0,
                            bounds,
                            storage,
                            meter,
                        )?
                        else {
                            return Ok(None);
                        };
                        let packed = PackedField {
                            key: field.key.clone(),
                            optional: field.optional,
                            value,
                        };
                        let Some(bits) = packed
                            .bit_len()
                            .and_then(|bits| variant_bits.checked_add(bits))
                        else {
                            return Ok(None);
                        };
                        variant_bits = bits;
                        packed_fields.push(packed);
                    }
                    variants.push(PackedObjectType {
                        identity: type_identity.clone(),
                        fields: packed_fields,
                        bit_len: variant_bits,
                    });
                }
                let (Some(type_bits), Some(payload_bits)) = (
                    bits_for_count(variants.len()),
                    variants.iter().map(|variant| variant.bit_len).max(),
                ) else {
                    return Ok(None);
                };
                let Some(next) = 1usize
                    .checked_add(usize::from(type_bits))
                    .and_then(|bits| bits.checked_add(payload_bits))
                    .and_then(|bits| bit_len.checked_add(bits))
                else {
                    return Ok(None);
                };
                bit_len = next;
                objects.push(PackedObject {
                    key: object_key.clone(),
                    variants,
                    type_bits,
                    payload_bits,
                });
            }
            packed_populations.push(PackedPopulation {
                key: population.key.clone(),
                objects,
            });
        }
        Ok(Some(Self {
            populations: packed_populations,
            bit_len,
        }))
    }

    /// Derive the same authoritative layout while charging each checked
    /// population, object, variant, field, and reference occurrence before it
    /// is visited. The bounded layout constructor remains the sole packer.
    pub(crate) fn new_metered<E>(
        populations: &[StatePopulation],
        universes: &BTreeMap<DeclarationKey, Vec<String>>,
        fields: &BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
        binary64: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<Self>, PackedLayoutBuildError<E>> {
        Self::build(
            populations,
            universes,
            fields,
            references,
            binary64,
            bounds,
            storage,
            meter,
        )
    }

    /// Pack a state in this layout, or return `None` when it lies outside it.
    ///
    /// # Errors
    ///
    /// The kernel stop of the integer offset arithmetic.
    #[implements("FR-101-AC-21")]
    pub fn pack(
        &self,
        state: &ModelState,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<PackedModelState>, Stop> {
        if !state.extents.is_empty() || state.populations.len() != self.populations.len() {
            return Ok(None);
        }
        let mut writer = BitWriter::default();
        for population in &self.populations {
            bounds.poll()?;
            let Some(members) = state.populations.get(&population.key) else {
                return Ok(None);
            };
            for object in &population.objects {
                let Some(value) = members.get(object.key.as_str()) else {
                    writer.write_bit(false);
                    writer.write_zeroes(usize::from(object.type_bits) + object.payload_bits);
                    continue;
                };
                writer.write_bit(true);
                let Some((index, variant)) = object
                    .variants
                    .iter()
                    .enumerate()
                    .find(|(_, variant)| variant.identity == value.type_identity)
                else {
                    return Ok(None);
                };
                writer.write(index as u64, object.type_bits);
                if value.fields.len() > variant.fields.len() {
                    return Ok(None);
                }
                if value
                    .fields
                    .keys()
                    .any(|key| !variant.fields.iter().any(|field| field.key == *key))
                {
                    return Ok(None);
                }
                let start = writer.bit_len;
                for field in &variant.fields {
                    match value.fields.get(&field.key) {
                        Some(value) => {
                            if field.optional {
                                writer.write_bit(true);
                            }
                            if field
                                .value
                                .pack(value, &mut writer, bounds, storage)?
                                .is_none()
                            {
                                return Ok(None);
                            }
                        }
                        None if field.optional => {
                            writer.write_bit(false);
                            writer.write_zeroes(field.value.bit_len().expect("validated field"));
                        }
                        None => return Ok(None),
                    }
                }
                let Some(padding) = object.payload_bits.checked_sub(writer.bit_len - start) else {
                    return Ok(None);
                };
                writer.write_zeroes(padding);
            }
            if members.keys().any(|key| {
                !population
                    .objects
                    .iter()
                    .any(|object| object.key.as_str() == key.as_ref())
            }) {
                return Ok(None);
            }
        }
        if state.populations.keys().any(|key| {
            !self
                .populations
                .iter()
                .any(|population| population.key == *key)
        }) || writer.bit_len != self.bit_len
        {
            return Ok(None);
        }
        Ok(Some(PackedModelState(writer.bytes)))
    }

    /// Reconstruct the typed state represented by `packed`; `None` when the
    /// bytes are not a state of this layout.
    ///
    /// # Errors
    ///
    /// The kernel stop of rebuilding a field value.
    #[implements("FR-101-AC-21")]
    pub fn unpack(
        &self,
        packed: &PackedModelState,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ModelState>, Stop> {
        let mut reader = BitReader::new(&packed.0, self.bit_len);
        let mut populations = BTreeMap::new();
        for population in &self.populations {
            bounds.poll()?;
            let mut members = BTreeMap::new();
            for object in &population.objects {
                let Some(present) = reader.read_bit() else {
                    return Ok(None);
                };
                if !present {
                    if reader
                        .skip(usize::from(object.type_bits) + object.payload_bits)
                        .is_none()
                    {
                        return Ok(None);
                    }
                    continue;
                }
                let Some(variant) = reader
                    .read(object.type_bits)
                    .and_then(|index| usize::try_from(index).ok())
                    .and_then(|index| object.variants.get(index))
                else {
                    return Ok(None);
                };
                let start = reader.bit_index;
                let mut fields = BTreeMap::new();
                for field in &variant.fields {
                    let present = if field.optional {
                        match reader.read_bit() {
                            Some(present) => present,
                            None => return Ok(None),
                        }
                    } else {
                        true
                    };
                    if present {
                        let Some(value) = field.value.unpack(&mut reader, bounds, storage)? else {
                            return Ok(None);
                        };
                        fields.insert(
                            field.key.clone(),
                            StorageBox::admitted(value, bounds, storage)?,
                        );
                    } else if reader
                        .skip(field.value.bit_len().expect("validated field"))
                        .is_none()
                    {
                        return Ok(None);
                    }
                }
                if object
                    .payload_bits
                    .checked_sub(reader.bit_index - start)
                    .and_then(|padding| reader.skip(padding))
                    .is_none()
                {
                    return Ok(None);
                }
                members.insert(
                    Arc::<str>::from(object.key.as_str()),
                    Arc::new(StateObject {
                        type_identity: variant.identity.clone(),
                        fields,
                    }),
                );
            }
            populations.insert(population.key.clone(), Arc::new(members));
        }
        Ok((reader.bit_index == self.bit_len).then_some(ModelState {
            populations,
            extents: Vec::new(),
        }))
    }
}

/// The result of one kernel operation, with its stop as the error.
fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

impl PackedValueType {
    fn view_code_metered<E>(
        &self,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<PackedValueCode, PackedLayoutBuildError<E>> {
        match self {
            Self::Boolean => Ok(PackedValueCode::Boolean),
            Self::Binary64 => Ok(PackedValueCode::Binary64),
            Self::Integer { bits, .. } => Ok(PackedValueCode::Integer { width: *bits }),
            Self::Enum {
                variants,
                bits,
                declaration,
                ordered,
            } => {
                let mut copied = Vec::with_capacity(variants.len());
                for variant in variants {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    copied.push(variant.clone());
                }
                Ok(PackedValueCode::Enum {
                    declaration: declaration.clone(),
                    variants: copied,
                    width: *bits,
                    ordered: *ordered,
                })
            }
            Self::Reference {
                target,
                references,
                bits,
            } => {
                let mut copied = Vec::with_capacity(references.len());
                for reference in references {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    copied.push(reference.clone());
                }
                Ok(PackedValueCode::Reference {
                    target: target.clone(),
                    references: copied,
                    width: *bits,
                })
            }
            Self::Option { payload, .. } => {
                meter().map_err(PackedLayoutBuildError::Meter)?;
                Ok(PackedValueCode::Option {
                    payload: Box::new(payload.view_code_metered(meter)?),
                })
            }
        }
    }

    fn native_domain<E>(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
        depth: u8,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<super::native_ir::NativeValueDomain, PackedLayoutBuildError<E>> {
        use super::native_ir::{NativeReferenceIdentity as Ref, NativeValueDomain as Domain};
        Ok(match self {
            Self::Boolean => Domain::Boolean,
            Self::Binary64 => Domain::Binary64,
            Self::Integer { lower, upper, .. } => {
                meter().map_err(PackedLayoutBuildError::Meter)?;
                let lower_text = lower
                    .to_decimal_text(bounds, storage)
                    .map_err(PackedLayoutBuildError::Model)?;
                meter().map_err(PackedLayoutBuildError::Meter)?;
                let lower_value = lower
                    .checked_copy(bounds, storage)
                    .map_err(PackedLayoutBuildError::Model)?;
                meter().map_err(PackedLayoutBuildError::Meter)?;
                let upper_text = upper
                    .to_decimal_text(bounds, storage)
                    .map_err(PackedLayoutBuildError::Model)?;
                meter().map_err(PackedLayoutBuildError::Meter)?;
                let upper_value = upper
                    .checked_copy(bounds, storage)
                    .map_err(PackedLayoutBuildError::Model)?;
                Domain::Integer {
                    lower: lower_text.as_str().to_owned(),
                    upper: upper_text.as_str().to_owned(),
                    lower_value: Arc::new(lower_value),
                    upper_value: Arc::new(upper_value),
                }
            }
            Self::Enum {
                declaration,
                variants,
                ordered,
                ..
            } => {
                let mut copied = Vec::with_capacity(variants.len());
                for variant in variants {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    copied.push(variant.clone());
                }
                Domain::Enumeration {
                    declaration: declaration.clone(),
                    variants: copied,
                    ordered: *ordered,
                }
            }
            Self::Reference {
                target, references, ..
            } => {
                let mut copied = Vec::with_capacity(references.len());
                for reference in references {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    copied.push(Ref {
                        reference: reference.clone(),
                    });
                }
                Domain::Reference {
                    target: target.clone(),
                    identities: copied,
                }
            }
            Self::Option { payload, .. } => {
                meter().map_err(PackedLayoutBuildError::Meter)?;
                Domain::Optional {
                    inner: Box::new(payload.native_domain(
                        bounds,
                        storage,
                        depth.saturating_add(1),
                        meter,
                    )?),
                    depth: depth.saturating_add(1),
                }
            }
        })
    }

    fn new(
        value_type: &ValueType,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
        binary64: bool,
        depth: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        match Self::new_metered(
            value_type,
            references,
            binary64,
            depth,
            bounds,
            storage,
            &mut || Ok::<(), std::convert::Infallible>(()),
        ) {
            Ok(value) => Ok(value),
            Err(PackedLayoutBuildError::Model(stop)) => Err(stop),
            Err(PackedLayoutBuildError::Meter(never)) => match never {},
        }
    }

    fn new_metered<E>(
        value_type: &ValueType,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
        binary64: bool,
        depth: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<Self>, PackedLayoutBuildError<E>> {
        meter().map_err(PackedLayoutBuildError::Meter)?;
        if depth > 16 {
            return Ok(None);
        }
        Ok(match value_type {
            ValueType::Boolean => Some(Self::Boolean),
            ValueType::Float(ty) if binary64 && ty.width() == IeeeWidth::Binary64 => {
                Some(Self::Binary64)
            }
            ValueType::Int(interval) => {
                meter().map_err(PackedLayoutBuildError::Meter)?;
                let distance = completed(evaluate_integer_arithmetic(
                    IntegerArithmetic::Subtract(interval.upper(), interval.lower()),
                    None,
                    bounds,
                    storage,
                ))
                .map_err(PackedLayoutBuildError::Model)?;
                let Some(bits) = distance
                    .to_u64()
                    .and_then(|distance| distance.checked_add(1))
                    .and_then(bits_for_u64)
                else {
                    return Ok(None);
                };
                meter().map_err(PackedLayoutBuildError::Meter)?;
                Some(Self::Integer {
                    lower: StorageBox::admitted(
                        interval
                            .lower()
                            .checked_copy(bounds, storage)
                            .map_err(PackedLayoutBuildError::Model)?,
                        bounds,
                        storage,
                    )
                    .map_err(PackedLayoutBuildError::Model)?,
                    // The upper endpoint is a separate retained domain value.
                    // Charge it before the owner-bounded copy.
                    upper: {
                        meter().map_err(PackedLayoutBuildError::Meter)?;
                        StorageBox::admitted(
                            interval
                                .upper()
                                .checked_copy(bounds, storage)
                                .map_err(PackedLayoutBuildError::Model)?,
                            bounds,
                            storage,
                        )
                        .map_err(PackedLayoutBuildError::Model)?
                    },
                    bits,
                })
            }
            ValueType::Enum(shape) => {
                let mut variants = Vec::new();
                for variant in shape.variants() {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    variants.push(variant.clone());
                }
                let ordered = shape.is_ordered();
                let declaration = variants.first().map(|variant| variant.owner().clone());
                bits_for_count(variants.len()).and_then(|bits| {
                    declaration.map(|declaration| Self::Enum {
                        bits,
                        variants,
                        ordered,
                        declaration,
                    })
                })
            }
            ValueType::Reference(target) => {
                let Some(source) = references.get(target) else {
                    return Ok(None);
                };
                let mut copied = Vec::with_capacity(source.len());
                for reference in source {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    copied.push(reference.clone());
                }
                bits_for_count(copied.len()).map(|bits| Self::Reference {
                    bits,
                    target: target.clone(),
                    references: copied,
                })
            }
            ValueType::Option(payload) => {
                let Some(inner) = Self::new_metered(
                    payload,
                    references,
                    binary64,
                    depth + 1,
                    bounds,
                    storage,
                    meter,
                )
                .map_err(|error| error)?
                else {
                    return Ok(None);
                };
                meter().map_err(PackedLayoutBuildError::Meter)?;
                Some(Self::Option {
                    payload: Box::new(inner),
                    payload_type: StorageBox::admitted(
                        payload
                            .checked_copy(bounds, storage)
                            .map_err(PackedLayoutBuildError::Model)?,
                        bounds,
                        storage,
                    )
                    .map_err(PackedLayoutBuildError::Model)?,
                })
            }
            _ => None,
        })
    }

    fn bit_len(&self) -> Option<usize> {
        Some(match self {
            Self::Boolean => 1,
            Self::Binary64 => 64,
            Self::Integer { bits, .. } | Self::Enum { bits, .. } | Self::Reference { bits, .. } => {
                usize::from(*bits)
            }
            Self::Option { payload, .. } => 1usize.checked_add(payload.bit_len()?)?,
        })
    }

    /// Write `value`; `None` when it lies outside this type.
    fn pack(
        &self,
        value: &Value,
        writer: &mut BitWriter,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<()>, Stop> {
        match (self, value) {
            (Self::Boolean, Value::Boolean(value)) => writer.write_bit(*value),
            (Self::Binary64, Value::Float(value)) if value.width() == IeeeWidth::Binary64 => {
                writer.write(value.bits(), 64);
            }
            (Self::Integer { lower, upper, bits }, Value::Integer(value)) => {
                if value < &**lower || value > &**upper {
                    return Ok(None);
                }
                let offset = completed(evaluate_integer_arithmetic(
                    IntegerArithmetic::Subtract(value, lower),
                    None,
                    bounds,
                    storage,
                ))?;
                let Some(offset) = offset.to_u64() else {
                    return Ok(None);
                };
                writer.write(offset, *bits);
            }
            (Self::Enum { variants, bits, .. }, Value::Enum(value)) => {
                let Some(rank) = variants
                    .iter()
                    .position(|variant| *variant == *value.variant())
                    .filter(|rank| u32::try_from(*rank).ok() == Some(value.rank()))
                else {
                    return Ok(None);
                };
                writer.write(rank as u64, *bits);
            }
            (
                Self::Reference {
                    references, bits, ..
                },
                Value::Reference(value),
            ) => {
                let Some(rank) = references.iter().position(|reference| reference == value) else {
                    return Ok(None);
                };
                writer.write(rank as u64, *bits);
            }
            (Self::Option { payload, .. }, Value::Option(value)) => match value.payload() {
                Some(value) => {
                    writer.write_bit(true);
                    return payload.pack(value, writer, bounds, storage);
                }
                None => {
                    writer.write_bit(false);
                    writer.write_zeroes(payload.bit_len().expect("validated option payload"));
                }
            },
            _ => return Ok(None),
        }
        Ok(Some(()))
    }

    /// Read one value; `None` when the bits are not a value of this type.
    fn unpack(
        &self,
        reader: &mut BitReader<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Value>, Stop> {
        Ok(match self {
            Self::Boolean => reader.read_bit().map(Value::Boolean),
            Self::Binary64 => reader
                .read(64)
                .map(|bits| Value::Float(IeeeValue::binary64(bits))),
            Self::Integer { lower, bits, .. } => {
                let Some(offset) = reader.read(*bits) else {
                    return Ok(None);
                };
                Some(Value::Integer(completed(evaluate_integer_arithmetic(
                    IntegerArithmetic::Add(lower, &Integer::from(offset)),
                    None,
                    bounds,
                    storage,
                ))?))
            }
            Self::Enum { variants, bits, .. } => {
                let Some(rank) = reader.read(*bits).and_then(|rank| u32::try_from(rank).ok())
                else {
                    return Ok(None);
                };
                let Some(variant) = usize::try_from(rank)
                    .ok()
                    .and_then(|rank| variants.get(rank))
                else {
                    return Ok(None);
                };
                Some(Value::Enum(EnumMember::construct(
                    variant.clone(),
                    rank,
                    bounds,
                    storage,
                )?))
            }
            Self::Reference {
                references, bits, ..
            } => reader
                .read(*bits)
                .and_then(|rank| usize::try_from(rank).ok())
                .and_then(|rank| references.get(rank))
                .map(|reference| Value::Reference(reference.clone())),
            Self::Option {
                payload,
                payload_type,
            } => {
                let Some(present) = reader.read_bit() else {
                    return Ok(None);
                };
                let payload = if present {
                    let Some(value) = payload.unpack(reader, bounds, storage)? else {
                        return Ok(None);
                    };
                    Some(value)
                } else {
                    if reader
                        .skip(payload.bit_len().expect("validated option payload"))
                        .is_none()
                    {
                        return Ok(None);
                    }
                    None
                };
                Some(completed(OptionValue::construct(
                    payload_type.checked_copy(bounds, storage)?,
                    payload,
                    bounds,
                    storage,
                ))?)
            }
        })
    }
}

fn bits_for_count(count: usize) -> Option<u8> {
    if count == 0 {
        return None;
    }
    Some(if count <= 1 {
        0
    } else {
        (usize::BITS - (count - 1).leading_zeros()) as u8
    })
}

fn bits_for_u64(count: u64) -> Option<u8> {
    if count == 0 {
        return None;
    }
    Some(if count <= 1 {
        0
    } else {
        (u64::BITS - (count - 1).leading_zeros()) as u8
    })
}

#[derive(Default)]
struct BitWriter {
    bytes: Vec<u8>,
    bit_len: usize,
}

impl BitWriter {
    fn write_bit(&mut self, value: bool) {
        if self.bit_len.is_multiple_of(8) {
            self.bytes.push(0);
        }
        if value {
            self.bytes[self.bit_len / 8] |= 1 << (self.bit_len % 8);
        }
        self.bit_len += 1;
    }

    fn write(&mut self, value: u64, bits: u8) {
        for bit in 0..bits {
            self.write_bit((value & (1 << bit)) != 0);
        }
    }

    fn write_zeroes(&mut self, bits: usize) {
        for _ in 0..bits {
            self.write_bit(false);
        }
    }
}

struct BitReader<'a> {
    bytes: &'a [u8],
    bit_len: usize,
    bit_index: usize,
}

impl<'a> BitReader<'a> {
    fn new(bytes: &'a [u8], bit_len: usize) -> Self {
        Self {
            bytes,
            bit_len,
            bit_index: 0,
        }
    }

    fn read_bit(&mut self) -> Option<bool> {
        if self.bit_index >= self.bit_len {
            return None;
        }
        let value = *self.bytes.get(self.bit_index / 8)? & (1 << (self.bit_index % 8)) != 0;
        self.bit_index += 1;
        Some(value)
    }

    fn read(&mut self, bits: u8) -> Option<u64> {
        let mut value = 0;
        for bit in 0..bits {
            if self.read_bit()? {
                value |= 1 << bit;
            }
        }
        Some(value)
    }

    fn skip(&mut self, bits: usize) -> Option<()> {
        self.bit_index = self.bit_index.checked_add(bits)?;
        (self.bit_index <= self.bit_len).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::native_ir::NativeFiniteCode;
    use super::*;
    use ix_trace_rs::trace;

    /// Runs `run` under the fixture bounds and storage.
    fn roomy<R>(run: impl FnOnce(&Bounds, &StorageBudget) -> R) -> R {
        let (bounds, storage) = crate::test_support::context();
        run(&bounds, &storage)
    }

    fn checked_native_layout(layout: &PackedLayout) -> super::super::native_ir::NativeStateLayout {
        use super::super::native_ir::{
            NativeFieldLayout, NativeObjectIdentity, NativeObjectLayout, NativeReferenceIdentity,
            NativeStateLayout, NativeValueDomain, NativeVariantLayout,
        };

        fn domain(code: &PackedValueCode) -> NativeValueDomain {
            match code {
                PackedValueCode::Boolean => NativeValueDomain::Boolean,
                PackedValueCode::Binary64 => NativeValueDomain::Binary64,
                PackedValueCode::Integer { .. } => NativeValueDomain::Integer {
                    lower: "0".into(),
                    upper: "0".into(),
                    lower_value: Arc::new(Integer::zero()),
                    upper_value: Arc::new(Integer::zero()),
                },
                PackedValueCode::Enum {
                    declaration,
                    variants,
                    ordered,
                    ..
                } => NativeValueDomain::Enumeration {
                    declaration: declaration.clone(),
                    variants: variants.clone(),
                    ordered: *ordered,
                },
                PackedValueCode::Reference {
                    target, references, ..
                } => NativeValueDomain::Reference {
                    target: target.clone(),
                    identities: references
                        .iter()
                        .cloned()
                        .map(|reference| NativeReferenceIdentity { reference })
                        .collect(),
                },
                PackedValueCode::Option { payload } => NativeValueDomain::Optional {
                    inner: Box::new(domain(payload)),
                    depth: 1,
                },
            }
        }

        let owner = layout.view();
        let references = owner
            .objects
            .iter()
            .flat_map(|object| object.variants.iter())
            .flat_map(|variant| variant.fields.iter())
            .flat_map(|field| {
                fn refs(code: &PackedValueCode) -> Vec<filament_exact::ObjectReference> {
                    match code {
                        PackedValueCode::Reference { references, .. } => references.clone(),
                        PackedValueCode::Option { payload } => refs(payload),
                        _ => Vec::new(),
                    }
                }
                refs(&field.code)
            })
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .map(|reference| NativeReferenceIdentity { reference })
            .collect::<Vec<_>>();
        let mut slots = std::collections::BTreeMap::new();
        let objects = owner
            .objects
            .iter()
            .map(|object| {
                let variants = object
                    .variants
                    .iter()
                    .map(|variant| {
                        let fields = variant
                            .fields
                            .iter()
                            .map(|field| {
                                let next = u32::try_from(slots.len())
                                    .expect("fixture field count fits u32");
                                let index = *slots.entry(field.identity.clone()).or_insert(next);
                                NativeFieldLayout {
                                    index,
                                    owner: None,
                                    declaration: field.identity.clone(),
                                    name: "field".into(),
                                    domain: domain(&field.code),
                                    optional: field.optional,
                                    bit_offset: field.bit_offset,
                                    bit_width: u8::try_from(field.bit_width)
                                        .expect("fixture field width fits"),
                                }
                            })
                            .collect();
                        NativeVariantLayout {
                            declaration: variant.identity.clone(),
                            effective: None,
                            conforms_to: Vec::new(),
                            fields,
                        }
                    })
                    .collect();
                NativeObjectLayout {
                    identity: NativeObjectIdentity {
                        population: object.population.clone(),
                        key: object.key.as_bytes().to_vec(),
                        universe: references
                            .iter()
                            .find(|reference| {
                                reference.reference.object().as_str().as_bytes()
                                    == object.key.as_bytes()
                            })
                            .map(|reference| reference.reference.universe().clone()),
                    },
                    variants,
                    presence_bit: object.presence_bit_offset,
                    variant_bit: object.type_tag_bit_offset,
                    variant_width: object.type_tag_width,
                }
            })
            .collect();
        NativeStateLayout {
            objects,
            references,
            bit_len: owner.bit_len,
        }
    }

    fn integer_type(lower: i64, upper: i64) -> ValueType {
        roomy(|bounds, storage| {
            ValueType::Int(
                filament_exact::IntegerInterval::construct(
                    Integer::from(lower),
                    Integer::from(upper),
                    bounds,
                    storage,
                )
                .expect("nonempty integer range"),
            )
        })
    }

    fn option_value(payload_type: &ValueType, payload: Option<Value>) -> Value {
        roomy(|bounds, storage| {
            completed(OptionValue::construct(
                payload_type
                    .checked_copy(bounds, storage)
                    .expect("roomy bounds"),
                payload,
                bounds,
                storage,
            ))
            .expect("roomy bounds")
        })
    }

    fn enum_value(variant: filament_exact::VariantId, rank: u32) -> Value {
        roomy(|bounds, storage| {
            Value::Enum(
                EnumMember::construct(variant, rank, bounds, storage).expect("roomy bounds"),
            )
        })
    }
    fn pack(layout: &PackedLayout, state: &ModelState) -> Option<PackedModelState> {
        roomy(|bounds, storage| layout.pack(state, bounds, storage).expect("roomy bounds"))
    }

    fn unpack(layout: &PackedLayout, packed: &PackedModelState) -> Option<ModelState> {
        roomy(|bounds, storage| {
            layout
                .unpack(packed, bounds, storage)
                .expect("roomy bounds")
        })
    }

    fn admitted<T>(value: T) -> StorageBox<T> {
        roomy(|bounds, storage| StorageBox::admitted(value, bounds, storage).expect("roomy bounds"))
    }

    fn declaration(name: &str) -> DeclarationKey {
        DeclarationKey {
            package: "packed-test".to_owned(),
            node: name.to_owned(),
        }
    }

    fn state_with_value(value: Value) -> ModelState {
        ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("object-type"),
                        fields: BTreeMap::from([(declaration("field"), admitted(value))]),
                    }),
                )])),
            )]),
            extents: Vec::new(),
        }
    }

    fn state(value: i64) -> ModelState {
        state_with_value(Value::Integer(Integer::from(value)))
    }

    fn field_value(state: &ModelState) -> &Value {
        &state.populations[&declaration("population")]["member"].fields[&declaration("field")]
    }

    fn layout(value_type: ValueType) -> PackedLayout {
        layout_with_references(value_type, &BTreeMap::new())
    }

    fn layout_with_references(
        value_type: ValueType,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
    ) -> PackedLayout {
        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("object-type")],
            symmetric: false,
        };
        let fields = BTreeMap::from([(
            declaration("object-type"),
            std::sync::Arc::new(vec![StateField {
                key: declaration("field"),
                name: "value".to_owned(),
                value_type: admitted(value_type),
                optional: false,
            }]),
        )]);
        roomy(|bounds, storage| {
            PackedLayout::new(
                &[population],
                &BTreeMap::from([(declaration("population"), vec!["member".to_owned()])]),
                &fields,
                references,
                true,
                bounds,
                storage,
            )
            .expect("roomy bounds")
        })
        .expect("bounded scalar types have a packed layout")
    }

    fn two_field_layout(first_type: ValueType, first_optional: bool) -> PackedLayout {
        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("object-type")],
            symmetric: false,
        };
        let fields = BTreeMap::from([(
            declaration("object-type"),
            Arc::new(vec![
                StateField {
                    key: declaration("first"),
                    name: "first".to_owned(),
                    value_type: admitted(first_type),
                    optional: first_optional,
                },
                StateField {
                    key: declaration("second"),
                    name: "second".to_owned(),
                    value_type: admitted(ValueType::Boolean),
                    optional: false,
                },
            ]),
        )]);
        roomy(|bounds, storage| {
            PackedLayout::new(
                &[population],
                &BTreeMap::from([(declaration("population"), vec!["member".to_owned()])]),
                &fields,
                &BTreeMap::new(),
                true,
                bounds,
                storage,
            )
            .expect("roomy bounds")
        })
        .expect("finite fields have a packed layout")
    }

    fn two_field_state(first: Option<Value>, second: bool) -> ModelState {
        let mut fields = BTreeMap::new();
        if let Some(first) = first {
            fields.insert(declaration("first"), admitted(first));
        }
        fields.insert(declaration("second"), admitted(Value::Boolean(second)));
        ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("object-type"),
                        fields,
                    }),
                )])),
            )]),
            extents: Vec::new(),
        }
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn bounded_integer_layout_round_trips_and_is_injective() {
        let layout = layout(integer_type(-100, 100));
        let states: Vec<_> = (-100..=100).map(state).collect();
        let packed: Vec<_> = states
            .iter()
            .map(|state| pack(&layout, state).expect("inside declared range"))
            .collect();
        for (expected, packed_state) in states.iter().zip(&packed) {
            let unpacked = unpack(&layout, packed_state).expect("unpack");
            assert_eq!(pack(&layout, &unpacked), Some(packed_state.clone()));
            let Value::Integer(unpacked_value) = &*unpacked.populations[&declaration("population")]
                ["member"]
                .fields[&declaration("field")]
            else {
                panic!("unpacked value keeps its integer type");
            };
            let Value::Integer(expected_value) = &*expected.populations[&declaration("population")]
                ["member"]
                .fields[&declaration("field")]
            else {
                panic!("expected value has integer type");
            };
            assert_eq!(unpacked_value, expected_value);
        }
        for left in 0..packed.len() {
            for right in 0..packed.len() {
                assert_eq!(packed[left] == packed[right], left == right);
            }
        }
        assert!(pack(&layout, &state(101)).is_none());
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn unbounded_integer_type_has_no_packed_layout() {
        assert!(roomy(|bounds, storage| {
            PackedValueType::new(
                &ValueType::Integer,
                &BTreeMap::new(),
                true,
                0,
                bounds,
                storage,
            )
        })
        .expect("roomy bounds")
        .is_none());
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn boolean_enum_option_and_bounded_reference_values_round_trip() {
        let boolean_layout = layout(ValueType::Boolean);
        let boolean_state = state_with_value(Value::Boolean(true));
        let boolean = pack(&boolean_layout, &boolean_state).expect("boolean packs");
        let boolean_unpacked = unpack(&boolean_layout, &boolean).expect("boolean unpacks");
        assert!(matches!(
            field_value(&boolean_unpacked),
            Value::Boolean(true)
        ));

        let red = crate::test_ids::variant_id("packed-red");
        let blue = crate::test_ids::variant_id("packed-blue");
        let enum_type = roomy(|bounds, storage| {
            ValueType::Enum(
                filament_exact::EnumShape::construct(
                    true,
                    vec![red.clone(), blue.clone()],
                    bounds,
                    storage,
                )
                .expect("roomy bounds"),
            )
        });
        let enum_layout = layout(enum_type);
        for (variant, rank) in [(red, 0), (blue, 1)] {
            let enum_state = state_with_value(enum_value(variant, rank));
            let packed = pack(&enum_layout, &enum_state).expect("enum packs");
            let enum_unpacked = unpack(&enum_layout, &packed).expect("enum unpacks");
            let Value::Enum(actual) = field_value(&enum_unpacked) else {
                panic!("unpacked enum keeps its type");
            };
            let Value::Enum(expected) = field_value(&enum_state) else {
                panic!("source enum keeps its type");
            };
            assert_eq!(actual.variant(), expected.variant());
            assert_eq!(actual.rank(), expected.rank());
        }

        let bounded_integer = integer_type(0, 3);
        let option_type = roomy(|bounds, storage| {
            ValueType::option(integer_type(0, 3), bounds, storage).expect("roomy bounds")
        });
        let option_layout = layout(option_type);
        for payload in [None, Some(Value::Integer(Integer::from(2_i64)))] {
            let option_state = state_with_value(option_value(&bounded_integer, payload));
            let packed = pack(&option_layout, &option_state).expect("option packs");
            let option_unpacked = unpack(&option_layout, &packed).expect("option unpacks");
            let Value::Option(actual) = field_value(&option_unpacked) else {
                panic!("unpacked option keeps its type");
            };
            match (actual.payload(), field_value(&option_state)) {
                (None, Value::Option(expected)) => assert!(expected.payload().is_none()),
                (Some(Value::Integer(actual)), Value::Option(expected)) => {
                    let Some(Value::Integer(expected)) = expected.payload() else {
                        panic!("source option keeps its integer payload");
                    };
                    assert_eq!(actual, expected);
                }
                _ => panic!("packed option preserves its presence and value"),
            }
        }

        let target = crate::test_ids::effective_id("packed-target");
        let reference = roomy(|bounds, storage| {
            ObjectReference::construct(
                crate::test_ids::universe_id("packed-universe"),
                target.clone(),
                filament_exact::ObjectId::construct("member".to_owned(), bounds, storage)
                    .expect("valid object id"),
                bounds,
                storage,
            )
            .expect("roomy bounds")
        });
        let reference_type = ValueType::Reference(target.clone());
        let reference_layout = layout_with_references(
            reference_type,
            &BTreeMap::from([(target, vec![reference.clone()])]),
        );
        let reference_state = state_with_value(Value::Reference(reference.clone()));
        let packed = pack(&reference_layout, &reference_state).expect("bounded reference packs");
        let reference_unpacked = unpack(&reference_layout, &packed).expect("reference unpacks");
        let Value::Reference(actual) = field_value(&reference_unpacked) else {
            panic!("unpacked reference keeps its type");
        };
        assert_eq!(actual, &reference);
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn absent_optional_field_reserves_its_payload_before_following_fields() {
        let layout = two_field_layout(ValueType::Boolean, true);
        let packed = pack(&layout, &two_field_state(None, true)).expect("state packs");

        // Object-present bit, absent tag, zeroed Boolean payload, then true.
        assert_eq!(packed.bytes(), &[0x09]);
        assert_eq!(layout.view().bit_len, 4);
        assert_eq!(layout.view().byte_len, 1);
        let unpacked = unpack(&layout, &packed).expect("state unpacks");
        let object = &unpacked.populations[&declaration("population")]["member"];
        assert!(!object.fields.contains_key(&declaration("first")));
        assert!(matches!(
            &*object.fields[&declaration("second")],
            Value::Boolean(true)
        ));
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn nested_none_reserves_its_payload_before_following_fields() {
        let inner_type = ValueType::Boolean;
        let nested_type = roomy(|bounds, storage| {
            ValueType::option(ValueType::Boolean, bounds, storage).expect("roomy bounds")
        });
        let layout = two_field_layout(nested_type, false);
        let nested_none = option_value(&inner_type, None);
        let packed = pack(&layout, &two_field_state(Some(nested_none), true)).expect("state packs");

        // Object-present bit, nested None tag, zeroed Boolean payload, true.
        assert_eq!(packed.bytes(), &[0x09]);
        assert_eq!(layout.view().objects[0].variants[0].fields[0].bit_offset, 1);
        let unpacked = unpack(&layout, &packed).expect("state unpacks");
        let object = &unpacked.populations[&declaration("population")]["member"];
        assert!(matches!(
            &*object.fields[&declaration("first")],
            Value::Option(value) if value.payload().is_none()
        ));
        assert!(matches!(
            &*object.fields[&declaration("second")],
            Value::Boolean(true)
        ));
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn native_view_tracks_optional_none_bytes_and_padded_row() {
        let layout = two_field_layout(ValueType::Boolean, true);
        let packed = pack(&layout, &two_field_state(None, true)).expect("state packs");
        let owner = layout.view();
        let native = layout
            .native_view(&checked_native_layout(&layout))
            .expect("format-v1 view fits");
        let field = &native.objects[0].variants[0].fields[0];

        assert_eq!(native.bit_len, owner.bit_len);
        assert_eq!(native.logical_byte_len, owner.byte_len);
        assert_eq!(
            field.bit_offset,
            owner.objects[0].variants[0].fields[0].bit_offset
        );
        assert_eq!(field.bit_width, 2);
        assert_eq!(field.value_bit_offset, field.bit_offset + 1);
        assert!(field.optional);
        assert_eq!(packed.bytes(), &[0x09]);
        let padded = native.pad_logical_row(packed.bytes()).expect("row pads");
        assert_eq!(padded.len(), native.row_stride_bytes);
        assert_eq!(padded[0], 0x09);
        assert!(padded[1..].iter().all(|byte| *byte == 0));

        let inner_type = ValueType::Boolean;
        let nested_type = roomy(|bounds, storage| {
            ValueType::option(ValueType::Boolean, bounds, storage).expect("roomy bounds")
        });
        let nested_layout = two_field_layout(nested_type, false);
        let nested_none = option_value(&inner_type, None);
        let nested_packed = pack(&nested_layout, &two_field_state(Some(nested_none), true))
            .expect("nested-none state packs");
        let nested_native = nested_layout
            .native_view(&checked_native_layout(&nested_layout))
            .expect("format-v1 view fits");
        let nested_field = &nested_native.objects[0].variants[0].fields[0];
        assert_eq!(
            nested_field.bit_offset,
            nested_layout.view().objects[0].variants[0].fields[0].bit_offset
        );
        assert_eq!(nested_field.bit_width, 2);
        assert!(!nested_field.optional);
        assert!(matches!(
            &nested_field.finite_code,
            NativeFiniteCode::OptionalNoneThenPayloadPlusOne { .. }
        ));
        assert_eq!(nested_packed.bytes(), &[0x09]);
        let nested_padded = nested_native
            .pad_logical_row(nested_packed.bytes())
            .expect("nested row pads");
        assert_eq!(nested_padded[0], 0x09);
        assert!(nested_padded[1..].iter().all(|byte| *byte == 0));
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn native_view_keeps_multi_object_canonical_order_and_offsets() {
        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("object-type")],
            symmetric: false,
        };
        let fields = vec![StateField {
            key: declaration("flag"),
            name: "flag".into(),
            value_type: admitted(ValueType::Boolean),
            optional: false,
        }];
        let layout = roomy(|bounds, storage| {
            PackedLayout::new(
                &[population],
                &BTreeMap::from([(
                    declaration("population"),
                    vec!["zeta".into(), "alpha".into()],
                )]),
                &BTreeMap::from([(declaration("object-type"), Arc::new(fields))]),
                &BTreeMap::new(),
                true,
                bounds,
                storage,
            )
            .expect("two bounded identities have a packed layout")
        })
        .expect("finite fields have a packed layout");
        let owner = layout.view();
        let checked = checked_native_layout(&layout);
        let native = layout
            .native_view(&checked)
            .expect("owner matches checked rows");

        assert_eq!(
            owner
                .objects
                .iter()
                .map(|row| row.key.as_str())
                .collect::<Vec<_>>(),
            ["alpha", "zeta"]
        );
        assert_eq!(
            native
                .objects
                .iter()
                .map(|row| row.identity.key.as_slice())
                .collect::<Vec<_>>(),
            [b"alpha".as_slice(), b"zeta".as_slice()]
        );
        assert_eq!(
            native
                .objects
                .iter()
                .map(|row| row.variants[0].fields[0].bit_offset)
                .collect::<Vec<_>>(),
            [1, 3]
        );
        assert_eq!(
            native
                .objects
                .iter()
                .map(|row| row.variants[0].fields[0].finite_code.clone())
                .collect::<Vec<_>>(),
            [
                NativeFiniteCode::BooleanZeroOne,
                NativeFiniteCode::BooleanZeroOne
            ]
        );
        let mut mismatched_owner = owner;
        mismatched_owner.objects[0].variants[0].fields[0].bit_offset += 1;
        assert_eq!(
            super::super::native_ir::NativePackedLayoutView::from_packed_owner(
                &mismatched_owner,
                &checked,
            )
            .err(),
            Some(super::super::native_ir::NativePackedLayoutViewError::OwnerMismatch)
        );
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn native_view_preserves_a_field_crossing_a_word_boundary() {
        let mut state_fields = Vec::new();
        for index in 0..62 {
            state_fields.push(StateField {
                key: declaration(&format!("boolean-{index}")),
                name: format!("boolean-{index}"),
                value_type: admitted(ValueType::Boolean),
                optional: false,
            });
        }
        state_fields.push(StateField {
            key: declaration("crossing-integer"),
            name: "crossing-integer".to_owned(),
            value_type: admitted(integer_type(0, 7)),
            optional: false,
        });
        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("object-type")],
            symmetric: false,
        };
        let layout = roomy(|bounds, storage| {
            PackedLayout::new(
                &[population],
                &BTreeMap::from([(declaration("population"), vec!["member".to_owned()])]),
                &BTreeMap::from([(declaration("object-type"), Arc::new(state_fields))]),
                &BTreeMap::new(),
                true,
                bounds,
                storage,
            )
            .expect("roomy bounds")
        })
        .expect("finite fields have a packed layout");

        let owner = layout.view();
        let native = layout
            .native_view(&checked_native_layout(&layout))
            .expect("format-v1 view fits");
        let owner_field = owner.objects[0].variants[0]
            .fields
            .last()
            .expect("crossing field exists");
        let native_field = native.objects[0].variants[0]
            .fields
            .last()
            .expect("crossing field exists");
        assert_eq!(native_field.bit_offset, owner_field.bit_offset);
        assert_eq!(native_field.bit_width, owner_field.bit_width as u8);
        assert_eq!(native_field.bit_offset % 64, 63);
        assert_eq!(native_field.bit_width, 3);
        assert_eq!(
            native.bit_len,
            native_field.bit_offset + usize::from(native_field.bit_width)
        );
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn native_view_preserves_enum_and_reference_identity_codes() {
        let red = crate::test_ids::variant_id("native-view-red");
        let blue = crate::test_ids::variant_id("native-view-blue");
        let enum_type = roomy(|bounds, storage| {
            ValueType::Enum(
                filament_exact::EnumShape::construct(
                    true,
                    vec![red.clone(), blue.clone()],
                    bounds,
                    storage,
                )
                .expect("roomy bounds"),
            )
        });
        let enum_layout = layout(enum_type);
        let enum_view = enum_layout
            .native_view(&checked_native_layout(&enum_layout))
            .expect("enum view fits");
        let NativeFiniteCode::EnumerationOrdinal {
            declaration: enum_declaration,
            variants,
        } = &enum_view.objects[0].variants[0].fields[0].finite_code
        else {
            panic!("enum field retains its checked declaration-order code");
        };
        assert_eq!(variants, &[red.clone(), blue.clone()]);
        assert_eq!(enum_declaration, red.owner());

        let target = crate::test_ids::effective_id("native-view-target");
        let reference = roomy(|bounds, storage| {
            ObjectReference::construct(
                crate::test_ids::universe_id("native-view-universe"),
                target.clone(),
                filament_exact::ObjectId::construct("member".to_owned(), bounds, storage)
                    .expect("valid object id"),
                bounds,
                storage,
            )
            .expect("roomy bounds")
        });
        let reference_layout = layout_with_references(
            ValueType::Reference(target.clone()),
            &BTreeMap::from([(target.clone(), vec![reference.clone()])]),
        );
        let checked_reference_layout = checked_native_layout(&reference_layout);
        assert_eq!(
            checked_reference_layout.objects[0]
                .identity
                .universe
                .as_ref(),
            Some(reference.universe())
        );
        let reference_view = reference_layout
            .native_view(&checked_reference_layout)
            .expect("reference view fits");
        let NativeFiniteCode::ReferenceOrdinal {
            target: actual_target,
            identities,
        } = &reference_view.objects[0].variants[0].fields[0].finite_code
        else {
            panic!("reference field retains its exact identity code");
        };
        assert_eq!(actual_target, &target);
        assert_eq!(identities.len(), 1);
        assert_eq!(identities[0].reference, reference);
        assert_eq!(
            reference_view.objects[0].identity.universe.as_ref(),
            Some(reference_view.references[0].reference.universe())
        );
    }
}
