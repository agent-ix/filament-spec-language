// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101 typed packed model-state representation.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::{
    evaluate_integer_arithmetic, form_collection, from_admitted_map, Bounds, CollectionKind,
    CollectionType, EffectiveId, EnumMember, FieldValue, IeeeValue, IeeeWidth, Integer,
    IntegerArithmetic, MapType, ObjectReference, OptionValue, Outcome, PhysicalStop, Stop,
    StorageBox, StorageBudget, Value, ValueType,
};
use fsl_eval_kernel::model_rows::{ModelRowArena, ModelRowError, ModelRowId, RowTiles};
use fsl_eval_kernel::row_view::{FieldId, RowBuffer, RowRef, RowSchema, RowSchemaId};
use fsl_semantics::model::state::{ModelState, StateField, StateObject, StatePopulation};
use ix_trace_rs::implements;
use triomphe::Arc as SharedArc;

use super::sim_state::PackedStateMetadata;
use super::{ModelSimState, ModelStateProvenance};

static NEXT_PACKED_SCHEMA: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

/// One immutable layout for the finite scalar state fields of a checked model.
///
/// Populations whose key universe is not finite, types with values this layout
/// cannot encode, and states containing relationship extents use canonical
/// key bytes as their fallback representation.
#[derive(Clone, Debug)]
pub struct PackedLayout {
    schema: SharedArc<PackedSchema>,
    rows: ModelRowArena,
    pub(super) probe: Option<std::sync::Weak<dyn super::NativeExecutionProbe>>,
}

#[derive(Clone, Debug)]
struct PackedSchema {
    populations: Vec<PackedPopulation>,
    population_references: BTreeMap<DeclarationKey, Vec<ObjectReference>>,
    row: RowSchema,
    bit_len: usize,
}

impl PartialEq for PackedSchema {
    fn eq(&self, other: &Self) -> bool {
        self.populations == other.populations
            && self.population_references == other.population_references
            && self.row.byte_len == other.row.byte_len
            && self.row.bit_len == other.row.bit_len
            && self.bit_len == other.bit_len
    }
}

impl Eq for PackedSchema {}

impl PartialEq for PackedLayout {
    fn eq(&self, other: &Self) -> bool {
        self.schema == other.schema
    }
}

impl Eq for PackedLayout {}

/// A model state stored as a canonical little-endian packed row.
#[derive(Clone, Debug)]
pub struct PackedModelState {
    _rows: ModelRowArena,
    id: ModelRowId,
    schema: SharedArc<PackedSchema>,
}

impl PackedModelState {
    /// Borrow the exact encoded row while its owner and lease remain live.
    #[implements("FR-101-AC-21")]
    pub fn with_row_bytes<R>(&self, use_row: impl FnOnce(&[u8]) -> R) -> Result<R, ModelRowError> {
        self._rows.with_row(&self.id, use_row)
    }

    /// Borrow this state through its schema-checked row view for one call.
    pub fn with_row_view<R>(
        &self,
        visit: impl FnOnce(RowRef<'_>) -> R,
    ) -> Result<R, ModelRowError> {
        self._rows.with_row(&self.id, |bytes| {
            let row =
                RowRef::try_from_bytes(bytes, self.schema.row).map_err(|error| match error {
                    fsl_eval_kernel::row_view::RowReadError::InvalidSchema => {
                        ModelRowError::InvalidSchema
                    }
                    fsl_eval_kernel::row_view::RowReadError::InvalidLength
                    | fsl_eval_kernel::row_view::RowReadError::OutOfBounds => {
                        ModelRowError::InvalidLength
                    }
                    fsl_eval_kernel::row_view::RowReadError::NonCanonicalPadding => {
                        ModelRowError::NonCanonicalPadding
                    }
                    fsl_eval_kernel::row_view::RowReadError::WrongSchema => {
                        ModelRowError::WrongSchema
                    }
                })?;
            Ok(visit(row))
        })?
    }

    /// Borrow the packed row as bounded, contiguous, no-copy tiles.
    #[implements("FR-101-AC-21")]
    pub fn with_row_tiles<R>(
        &self,
        tile_bytes: usize,
        use_tiles: impl FnOnce(RowTiles<'_>) -> R,
    ) -> Result<R, ModelRowError> {
        self._rows.with_row_tiles(&self.id, tile_bytes, use_tiles)
    }
}

impl PartialEq for PackedModelState {
    fn eq(&self, other: &Self) -> bool {
        self.schema == other.schema
            && self
                ._rows
                .structurally_eq(&self.id, &other._rows, &other.id)
                .unwrap_or(false)
    }
}

impl Eq for PackedModelState {}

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
        /// `triomphe::Arc` permits this projection to report allocation
        /// failure instead of aborting in an infallible `Box::new`.
        payload: SharedArc<PackedValueCode>,
    },
}

/// A packed model payload with the provenance needed to restore its simulator
/// state exactly.
#[derive(Clone, Debug)]
pub struct PackedModelSnapshot {
    layout: SharedArc<PackedLayout>,
    state: PackedModelState,
    provenance: ModelStateProvenance,
    metadata: PackedStateMetadata,
}

impl PartialEq for PackedModelSnapshot {
    fn eq(&self, other: &Self) -> bool {
        self.layout == other.layout
            && self.state == other.state
            && self.provenance == other.provenance
    }
}

impl Eq for PackedModelSnapshot {}

/// Canonical-byte fallback retained when the checked model has no finite
/// packed layout or a particular state falls outside that layout.
#[derive(Clone, Debug)]
pub(crate) struct CanonicalModelSnapshot {
    key: Vec<u8>,
    provenance: ModelStateProvenance,
    metadata: PackedStateMetadata,
}

impl PartialEq for CanonicalModelSnapshot {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key && self.provenance == other.provenance
    }
}

impl Eq for CanonicalModelSnapshot {}

impl CanonicalModelSnapshot {
    pub(crate) fn new(
        key: Vec<u8>,
        provenance: ModelStateProvenance,
        metadata: PackedStateMetadata,
    ) -> Self {
        Self {
            key,
            provenance,
            metadata,
        }
    }

    pub(crate) fn key(&self) -> &[u8] {
        &self.key
    }

    pub(crate) fn restore(&self, state: ModelSimState) -> ModelSimState {
        ModelSimState::from_packed_parts_with_metadata(
            state.into_state(),
            self.provenance.clone(),
            self.metadata.clone(),
        )
    }
}

impl PackedModelSnapshot {
    pub(crate) fn pack(
        layout: SharedArc<PackedLayout>,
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
                metadata: state.packed_metadata(),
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
            .map(|state| {
                ModelSimState::from_packed_parts_with_metadata(
                    state,
                    self.provenance.clone(),
                    self.metadata.clone(),
                )
            }))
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

impl PackedObject {
    fn first_field_occurrence(&self, variant_index: usize, field_index: usize) -> bool {
        let Some(variant) = self.variants.get(variant_index) else {
            return false;
        };
        let Some(field) = variant.fields.get(field_index) else {
            return false;
        };
        !self.variants.iter().take(variant_index).any(|prior| {
            prior
                .fields
                .iter()
                .any(|candidate| candidate.key == field.key)
        }) && !variant
            .fields
            .iter()
            .take(field_index)
            .any(|candidate| candidate.key == field.key)
    }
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

pub(crate) enum PackedLayoutProjectionError<E> {
    Meter(E),
    Model(Stop),
    InvalidDimensions,
    Unsupported {
        field: DeclarationKey,
        kind: super::native_ir::NativeIrUnsupported,
    },
}

impl<E> From<Stop> for PackedLayoutBuildError<E> {
    fn from(stop: Stop) -> Self {
        Self::Model(stop)
    }
}

impl<E> From<Stop> for PackedLayoutProjectionError<E> {
    fn from(stop: Stop) -> Self {
        Self::Model(stop)
    }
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
        payload: SharedArc<PackedValueType>,
        payload_type: StorageBox<ValueType>,
    },
    Collection {
        kind: CollectionKind,
        minimum: u64,
        maximum: u64,
        length_bits: u8,
        element: SharedArc<PackedValueType>,
        collection_type: StorageBox<CollectionType>,
    },
    Map {
        minimum: u64,
        maximum: u64,
        length_bits: u8,
        key: SharedArc<PackedValueType>,
        value: SharedArc<PackedValueType>,
        map_type: StorageBox<MapType>,
    },
}

impl PackedLayout {
    /// Return this layout's fixed canonical row schema.
    #[must_use]
    pub fn row_schema(&self) -> RowSchema {
        self.schema.row
    }

    fn field_slot(
        &self,
        field: FieldId,
    ) -> Option<(&PackedPopulation, &PackedObject, &DeclarationKey)> {
        let wanted = usize::try_from(field.ordinal()).ok()?;
        let mut ordinal = 0usize;
        for population in &self.schema.populations {
            for object in &population.objects {
                for (variant_index, variant) in object.variants.iter().enumerate() {
                    for (field_index, packed_field) in variant.fields.iter().enumerate() {
                        if !object.first_field_occurrence(variant_index, field_index) {
                            continue;
                        }
                        if ordinal == wanted {
                            return Some((population, object, &packed_field.key));
                        }
                        ordinal = ordinal.checked_add(1)?;
                    }
                }
            }
        }
        None
    }

    fn object_slot(
        &self,
        population: &DeclarationKey,
        object: &ObjectReference,
    ) -> Option<(&PackedPopulation, &PackedObject)> {
        if !self
            .schema
            .population_references
            .get(population)
            .is_some_and(|references| references.iter().any(|candidate| candidate == object))
        {
            return None;
        }
        let population = self
            .schema
            .populations
            .iter()
            .find(|candidate| &candidate.key == population)?;
        let object_key = object.object().as_str();
        let packed_object = population
            .objects
            .iter()
            .find(|candidate| candidate.key == object_key)?;
        Some((population, packed_object))
    }

    /// Resolve one checked population/object/field identity to its concrete
    /// field slot in this layout.
    #[implements("FR-1097-AC-7")]
    pub fn field_id(
        &self,
        population: &DeclarationKey,
        object: &ObjectReference,
        field: &DeclarationKey,
    ) -> Result<FieldId, super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let (wanted_population, wanted_object) = self
            .object_slot(population, object)
            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownTarget))?;
        let expected_variant = {
            let original = object.object_type().original();
            DeclarationKey {
                package: original.package().to_owned(),
                node: original.node().to_owned(),
            }
        };
        let selected_variant = wanted_object
            .variants
            .iter()
            .find(|variant| variant.identity == expected_variant)
            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownTarget))?;
        if !selected_variant
            .fields
            .iter()
            .any(|candidate_field| candidate_field.key == *field)
        {
            return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownField));
        }
        let mut ordinal = 0usize;
        for candidate_population in &self.schema.populations {
            for candidate_object in &candidate_population.objects {
                for (variant_index, variant) in candidate_object.variants.iter().enumerate() {
                    for (field_index, candidate_field) in variant.fields.iter().enumerate() {
                        if !candidate_object.first_field_occurrence(variant_index, field_index) {
                            continue;
                        }
                        if candidate_population.key == wanted_population.key
                            && candidate_object.key == wanted_object.key
                            && candidate_field.key == *field
                        {
                            let ordinal = u32::try_from(ordinal).map_err(|_| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                            })?;
                            return Ok(FieldId::new(ordinal));
                        }
                        ordinal = ordinal.checked_add(1).ok_or_else(|| {
                            RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                        })?;
                    }
                }
            }
        }
        Err(RowLayoutError::new(RowLayoutErrorCode::UnknownField))
    }

    /// Apply one complete ordered set of updates to a borrowed parent row.
    /// All targets are validated against the original parent and the output
    /// is published only after the complete updated state has encoded.
    #[implements("FR-1097-AC-7")]
    pub fn apply_updates(
        &self,
        parent: RowRef<'_>,
        updates: &[super::super::runtime_contract::RowUpdate<'_>],
        out: &mut RowBuffer,
        bounds: &Bounds,
    ) -> Result<(), super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode, RowUpdate};

        #[derive(Clone, Eq, PartialEq)]
        enum Target {
            Field(usize, usize, DeclarationKey, DeclarationKey),
            Membership(usize, usize),
        }

        let reference_variant = |reference: &ObjectReference| {
            let original = reference.object_type().original();
            DeclarationKey {
                package: original.package().to_owned(),
                node: original.node().to_owned(),
            }
        };

        out.clear();
        let result = (|| {
            if parent.schema() != self.schema.row {
                return Err(RowLayoutError::new(RowLayoutErrorCode::WrongSchema));
            }
            let mut targets = Vec::new();
            targets
                .try_reserve_exact(updates.len())
                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
            for update in updates {
                bounds
                    .poll()
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Stopped))?;
                let target = match update {
                    RowUpdate::Field {
                        population,
                        object,
                        field,
                        ..
                    } => {
                        let field_id = self
                            .field_id(population, object, field)
                            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::UnknownField))?;
                        let (population_slot, object_slot, key) = self
                            .field_slot(field_id)
                            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownField))?;
                        let variant = reference_variant(object);
                        Target::Field(
                            self.schema
                                .populations
                                .iter()
                                .position(|candidate| candidate.key == population_slot.key)
                                .ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                })?,
                            population_slot
                                .objects
                                .iter()
                                .position(|candidate| candidate.key == object_slot.key)
                                .ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                })?,
                            key.clone(),
                            variant,
                        )
                    }
                    RowUpdate::Create { population, object }
                    | RowUpdate::Remove { population, object } => {
                        let (population_slot, object_slot) =
                            self.object_slot(population, object).ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::UnknownTarget)
                            })?;
                        Target::Membership(
                            self.schema
                                .populations
                                .iter()
                                .position(|candidate| candidate.key == population_slot.key)
                                .ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                })?,
                            population_slot
                                .objects
                                .iter()
                                .position(|candidate| candidate.key == object_slot.key)
                                .ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                })?,
                        )
                    }
                };
                if targets.contains(&target) {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::DuplicateTarget));
                }
                targets.push(target);
            }

            for (update, target) in updates.iter().zip(&targets) {
                let RowUpdate::Remove { .. } = update else {
                    continue;
                };
                if let Target::Membership(population, object) = target {
                    if targets.iter().any(|candidate| {
                        matches!(candidate, Target::Field(field_population, field_object, _, _)
                        if *field_population == *population && *field_object == *object)
                    }) {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath));
                    }
                }
            }

            let parent_bytes = parent.bytes();
            let mut parent_reader = BitReader::new(parent_bytes, self.schema.bit_len)
                .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
            for population in &self.schema.populations {
                for object in &population.objects {
                    let present = parent_reader
                        .read_bit()
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    if !present {
                        read_zero_bits(
                            &mut parent_reader,
                            usize::from(object.type_bits) + object.payload_bits,
                        )
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                        continue;
                    }
                    let variant_index = parent_reader
                        .read(object.type_bits)
                        .and_then(|index| usize::try_from(index).ok())
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    let variant = object
                        .variants
                        .get(variant_index)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    let payload_start = parent_reader.bit_index;
                    for field in &variant.fields {
                        if field.optional {
                            let present = parent_reader.read_bit().ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                            })?;
                            if !present {
                                read_zero_bits(
                                    &mut parent_reader,
                                    field.value.bit_len().ok_or_else(|| {
                                        RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                    })?,
                                )
                                .ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                })?;
                                continue;
                            }
                        }
                        if field
                            .value
                            .validate_bits_unbudgeted(&mut parent_reader, bounds)
                            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Stopped))?
                            .is_none()
                        {
                            return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                        }
                    }
                    let used = parent_reader
                        .bit_index
                        .checked_sub(payload_start)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    let padding = object
                        .payload_bits
                        .checked_sub(used)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    read_zero_bits(&mut parent_reader, padding)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                }
            }
            let mut bytes = Vec::new();
            bytes
                .try_reserve_exact(parent_bytes.len())
                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
            bytes.extend_from_slice(parent_bytes);

            let object_start = |wanted_population: usize, wanted_object: usize| {
                let mut offset = 0usize;
                for (population_index, population) in self.schema.populations.iter().enumerate() {
                    for (object_index, object) in population.objects.iter().enumerate() {
                        if population_index == wanted_population && object_index == wanted_object {
                            return Some((offset, object));
                        }
                        offset = offset
                            .checked_add(1)?
                            .checked_add(usize::from(object.type_bits))?
                            .checked_add(object.payload_bits)?;
                    }
                }
                None
            };
            let parent_variant = |population_index: usize,
                                  object_index: usize|
             -> Result<Option<usize>, RowLayoutError> {
                let (start, object) = object_start(population_index, object_index)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                if !read_row_bit(parent_bytes, start)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?
                {
                    return Ok(None);
                }
                let tag = read_row_bits(parent_bytes, start + 1, object.type_bits)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                let index = usize::try_from(tag)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                object
                    .variants
                    .get(index)
                    .map(|_| Some(index))
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))
            };
            let variant_for_reference = |object: &PackedObject,
                                         reference: &ObjectReference|
             -> Result<usize, RowLayoutError> {
                let original = reference.object_type().original();
                let identity = DeclarationKey {
                    package: original.package().to_owned(),
                    node: original.node().to_owned(),
                };
                object
                    .variants
                    .iter()
                    .position(|variant| variant.identity == identity)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownTarget))
            };

            for (update, target) in updates.iter().zip(&targets) {
                let Target::Membership(population_index, object_index) = target else {
                    continue;
                };
                let existing = parent_variant(*population_index, *object_index)?;
                let (is_create, reference) = match update {
                    RowUpdate::Create { object, .. } => (true, object),
                    RowUpdate::Remove { object, .. } => (false, object),
                    RowUpdate::Field { .. } => {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))
                    }
                };
                if is_create && existing.is_some() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::DuplicateTarget));
                }
                if !is_create && existing.is_none() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownTarget));
                }
                if !is_create {
                    let object = object_start(*population_index, *object_index)
                        .map(|(_, object)| object)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    if existing != Some(variant_for_reference(object, reference)?) {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownTarget));
                    }
                }
                if is_create {
                    let object = object_start(*population_index, *object_index)
                        .map(|(_, object)| object)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    let variant_index = variant_for_reference(object, reference)?;
                    let variant = object
                        .variants
                        .get(variant_index)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    for field in variant.fields.iter().filter(|field| !field.optional) {
                        let initialized =
                            updates.iter().zip(&targets).any(|(candidate, target)| {
                                matches!(
                                    candidate,
                                    RowUpdate::Field {
                                        object: reference,
                                        value: FieldValue::Present(_),
                                        ..
                                    }
                                ) && matches!(target, Target::Field(population, object, key, variant)
                                    if *population == *population_index
                                        && *object == *object_index
                                        && key == &field.key
                                        && variant == &reference_variant(reference))
                                    || (matches!(candidate, RowUpdate::Field {
                                        object: reference,
                                        value: FieldValue::Null,
                                        ..
                                    })
                                        && matches!(
                                            &field.value,
                                            PackedValueType::Option { .. }
                                        )
                                        && matches!(target, Target::Field(population, object, key, variant)
                                            if *population == *population_index
                                                && *object == *object_index
                                                && key == &field.key
                                                && variant == &reference_variant(reference)))
                            });
                        if !initialized {
                            return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath));
                        }
                    }
                }
            }

            let mut active_variants = Vec::new();
            active_variants
                .try_reserve_exact(targets.len())
                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
            for (update, target) in updates.iter().zip(&targets) {
                let Target::Field(population_index, object_index, field_key, expected_variant) =
                    target
                else {
                    active_variants.push(None);
                    continue;
                };
                let selected: Option<Option<&ObjectReference>> = updates
                    .iter()
                    .zip(&targets)
                    .find_map(|(candidate, candidate_target)| {
                        match (candidate, candidate_target) {
                            (
                                RowUpdate::Create { object, .. },
                                Target::Membership(candidate_population, candidate_object),
                            ) if *candidate_population == *population_index
                                && *candidate_object == *object_index =>
                            {
                                Some(Some(*object))
                            }
                            (
                                RowUpdate::Remove { .. },
                                Target::Membership(candidate_population, candidate_object),
                            ) if *candidate_population == *population_index
                                && *candidate_object == *object_index =>
                            {
                                Some(None)
                            }
                            _ => None,
                        }
                    });
                let variant_index = match selected {
                    Some(Some(reference)) => {
                        let object = object_start(*population_index, *object_index)
                            .map(|(_, object)| object)
                            .ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                            })?;
                        Some(variant_for_reference(object, reference)?)
                    }
                    Some(None) => {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath));
                    }
                    None => parent_variant(*population_index, *object_index)?,
                };
                let variant_index = variant_index
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownTarget))?;
                let object = object_start(*population_index, *object_index)
                    .map(|(_, object)| object)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                if !object.variants.get(variant_index).is_some_and(|variant| {
                    variant.identity == *expected_variant
                        && variant.fields.iter().any(|field| &field.key == field_key)
                }) {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownField));
                }
                active_variants.push(Some(variant_index));
                let _ = update;
            }

            for (update, target) in updates.iter().zip(&targets) {
                if !matches!(update, RowUpdate::Create { .. } | RowUpdate::Remove { .. }) {
                    continue;
                }
                let Target::Membership(population_index, object_index) = target else {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                };
                let (start, object) = object_start(*population_index, *object_index)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                zero_row_bits(
                    &mut bytes,
                    start,
                    1 + usize::from(object.type_bits) + object.payload_bits,
                )
                .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                if let RowUpdate::Create {
                    object: reference, ..
                } = update
                {
                    let index = variant_for_reference(object, reference)?;
                    set_row_bits(&mut bytes, start, 1, 1)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    set_row_bits(&mut bytes, start + 1, object.type_bits, index as u64)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                }
            }

            for (index, (update, target)) in updates.iter().zip(&targets).enumerate() {
                let RowUpdate::Field { value, .. } = update else {
                    continue;
                };
                let Target::Field(population_index, object_index, field_key, expected_variant) =
                    target
                else {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                };
                let (object_start, object) = object_start(*population_index, *object_index)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let variant_index = active_variants[index]
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let variant = object
                    .variants
                    .get(variant_index)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                if variant.identity != *expected_variant {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownTarget));
                }
                let mut field_offset = object_start
                    .checked_add(1)
                    .and_then(|offset| offset.checked_add(usize::from(object.type_bits)))
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let mut selected = None;
                for field in &variant.fields {
                    let width = field
                        .bit_len()
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    if &field.key == field_key {
                        selected = Some((field, field_offset));
                        break;
                    }
                    field_offset = field_offset
                        .checked_add(width)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                }
                let (field, field_offset) = selected
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownField))?;
                let field_bits = field
                    .value
                    .bit_len()
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let mut encoded = BitWriter::with_capacity(field_bits)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                let payload_offset = field_offset + usize::from(field.optional);
                match value {
                    FieldValue::Present(value) => {
                        if field
                            .value
                            .pack_unbudgeted(value, &mut encoded, bounds)
                            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Stopped))?
                            .is_none()
                            || encoded.failed
                        {
                            return Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain));
                        }
                        if field.optional {
                            set_row_bits(&mut bytes, field_offset, 1, 1).ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                            })?;
                        }
                        set_row_bit_slice(&mut bytes, payload_offset, &encoded.bytes, field_bits)
                            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    }
                    FieldValue::Absent if field.optional => {
                        zero_row_bits(
                            &mut bytes,
                            field_offset,
                            usize::from(field.optional) + field_bits,
                        )
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    }
                    FieldValue::Absent => {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath));
                    }
                    FieldValue::Null => {
                        let PackedValueType::Option { payload, .. } = &field.value else {
                            return Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain));
                        };
                        if field.optional {
                            set_row_bits(&mut bytes, field_offset, 1, 1).ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                            })?;
                        }
                        set_row_bits(&mut bytes, payload_offset, 1, 0).ok_or_else(|| {
                            RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                        })?;
                        zero_row_bits(
                            &mut bytes,
                            payload_offset + 1,
                            payload.bit_len().ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                            })?,
                        )
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    }
                }
            }

            out.try_extend_from_slice(&bytes)
                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
            RowRef::try_from_bytes(out.as_slice(), self.schema.row)
                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
            Ok(())
        })();
        if result.is_err() {
            out.clear();
        }
        result
    }

    /// Logical byte length of a packed state, excluding row-arena alignment.
    #[must_use]
    pub fn logical_byte_len(&self) -> usize {
        self.schema.bit_len.div_ceil(8)
    }

    /// Admit canonical native-layout bytes into this layout's owner-checked
    /// row arena. The native view omits the arena's zero-padded final words;
    /// those bytes are restored here before ordinary `unpack` is used.
    pub(crate) fn admit_native_bytes(
        &self,
        bytes: &[u8],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<PackedModelState>, Stop> {
        let logical_bytes = self.schema.bit_len.div_ceil(8);
        let tail_bits = self.schema.bit_len % 8;
        if bytes.len() != logical_bytes
            || (tail_bits != 0 && bytes.last().is_some_and(|last| last >> tail_bits != 0))
        {
            return Ok(None);
        }
        let Some(row_bytes) =
            packed_word_count(self.schema.bit_len).and_then(|words| words.checked_mul(8))
        else {
            return Ok(None);
        };
        bounds.poll()?;
        let lease_bytes = ModelRowArena::one_row_storage_bytes(row_bytes);
        let lease = match storage.reserve(u64::try_from(lease_bytes).unwrap_or(u64::MAX)) {
            Ok(lease) => lease,
            Err(Stop::Cancelled { cause }) => return Err(Stop::Cancelled { cause }),
            Err(_) => return Ok(None),
        };
        let mut row = Vec::new();
        row.try_reserve_exact(row_bytes).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: row_bytes,
            })
        })?;
        row.extend_from_slice(bytes);
        row.resize(row_bytes, 0);
        let id = match self.rows.intern_owned_leased(row, lease) {
            Ok(id) => id,
            Err(ModelRowError::Allocation) => return Ok(None),
            Err(
                ModelRowError::OffsetOverflow
                | ModelRowError::ReferenceOverflow
                | ModelRowError::WrongOwner
                | ModelRowError::UnknownRow
                | ModelRowError::EmptyTile
                | ModelRowError::InsufficientLease
                | ModelRowError::InvalidSchema
                | ModelRowError::InvalidLength
                | ModelRowError::NonCanonicalPadding
                | ModelRowError::WrongSchema,
            ) => return Ok(None),
        };
        Ok(Some(PackedModelState {
            _rows: self.rows.clone(),
            id,
            schema: SharedArc::clone(&self.schema),
        }))
    }

    /// Estimate retained schema descriptor bytes from actual vector
    /// capacities. Shared `StorageBox` payloads are counted as handles; their
    /// backing values belong to the checked model and are not double charged.
    #[must_use]
    #[implements("FR-101-AC-22")]
    pub fn estimated_descriptor_bytes(&self) -> usize {
        self.schema.estimated_resident_bytes()
    }

    /// Estimate retained row-arena bytes from the actual arena capacities.
    #[must_use]
    #[implements("FR-101-AC-22")]
    pub fn estimated_row_storage_bytes(&self) -> usize {
        self.rows.estimated_resident_bytes()
    }

    /// Estimate one snapshot's shell and the backing retained by its handles.
    #[must_use]
    #[implements("FR-101-AC-22", "FR-277-AC-1")]
    pub fn estimated_snapshot_retained_bytes(
        &self,
        state: &ModelSimState,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<usize>, Stop> {
        let Some(metadata_bytes) = state.packed_metadata_retained_bytes(bounds, storage)? else {
            return Ok(None);
        };
        Ok(std::mem::size_of::<PackedModelSnapshot>()
            .checked_add(metadata_bytes)
            .filter(|bytes| *bytes != usize::MAX))
    }

    /// Fixed packed-row buffer size in bytes, including word padding.
    #[must_use]
    #[implements("FR-101-AC-21")]
    pub fn packed_row_bytes(&self) -> usize {
        packed_word_count(self.schema.bit_len)
            .and_then(|words| words.checked_mul(8))
            .unwrap_or(usize::MAX)
    }

    /// Return the authoritative field offsets and finite codes for this
    /// layout, preserving the packer's object, variant, and field order.
    #[implements("FR-101-AC-21")]
    pub fn view(&self) -> Result<PackedLayoutView, super::native_ir::NativePackedLayoutViewError> {
        match self.view_metered(&mut || Ok::<(), std::convert::Infallible>(())) {
            Ok(view) => Ok(view),
            Err(PackedLayoutProjectionError::Meter(never)) => match never {},
            Err(PackedLayoutProjectionError::Model(_)) => {
                Err(super::native_ir::NativePackedLayoutViewError::OwnerAllocation)
            }
            Err(PackedLayoutProjectionError::InvalidDimensions) => {
                Err(super::native_ir::NativePackedLayoutViewError::InvalidDimensions)
            }
            Err(PackedLayoutProjectionError::Unsupported { .. }) => {
                Err(super::native_ir::NativePackedLayoutViewError::UnsupportedOwnerField)
            }
        }
    }

    #[implements("FR-101-AC-21")]
    pub(crate) fn view_metered<E>(
        &self,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<PackedLayoutView, PackedLayoutProjectionError<E>> {
        let word_count = packed_word_count(self.schema.bit_len)
            .ok_or(PackedLayoutProjectionError::InvalidDimensions)?;
        let mut objects = Vec::new();
        let mut object_offset = 0usize;
        for population in &self.schema.populations {
            meter().map_err(PackedLayoutProjectionError::Meter)?;
            for object in &population.objects {
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                let presence_bit_offset = object_offset;
                let type_tag_bit_offset = presence_bit_offset + 1;
                let payload_bit_offset = type_tag_bit_offset + usize::from(object.type_bits);
                let mut variants = fallible_vec(object.variants.len())?;
                for variant in &object.variants {
                    meter().map_err(PackedLayoutProjectionError::Meter)?;
                    let mut field_offset = payload_bit_offset;
                    let mut fields = fallible_vec(variant.fields.len())?;
                    for field in &variant.fields {
                        meter().map_err(PackedLayoutProjectionError::Meter)?;
                        let bit_width = field.bit_len().expect("validated packed field");
                        fields.push(PackedFieldView {
                            identity: fallible_declaration_key(&field.key)?,
                            bit_offset: field_offset,
                            bit_width,
                            optional: field.optional,
                            code: field.value.view_code_metered(&field.key, meter)?,
                        });
                        field_offset += bit_width;
                    }
                    variants.push(PackedVariantView {
                        identity: fallible_declaration_key(&variant.identity)?,
                        fields,
                    });
                }
                objects.try_reserve(1).map_err(|_| {
                    Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: objects
                            .len()
                            .saturating_add(1)
                            .saturating_mul(std::mem::size_of::<PackedObjectView>()),
                    })
                })?;
                objects.push(PackedObjectView {
                    population: fallible_declaration_key(&population.key)?,
                    key: fallible_string(&object.key)?,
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
            bit_len: self.schema.bit_len,
            byte_len: self.schema.bit_len.div_ceil(8),
            word_width_bits: 64,
            word_count,
            byte_order: PackedByteOrder::LittleEndian,
            bit_order: PackedBitOrder::LeastSignificantBitFirst,
            word_order: PackedWordOrder::LeastSignificantChunkFirst,
            partial_word_padding: PackedPadding::Zero,
            objects,
        })
    }

    /// Project the exact packer layout into the shared native v1 descriptor.
    /// The projection reads this layout's metadata and does not re-pack state.
    #[implements("FR-101-AC-21")]
    pub fn native_view(
        &self,
        checked_layout: &super::native_ir::NativeStateLayout,
    ) -> Result<
        super::native_ir::NativePackedLayoutView,
        super::native_ir::NativePackedLayoutViewError,
    > {
        super::native_ir::NativePackedLayoutView::from_packed_owner(&self.view()?, checked_layout)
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
        PackedLayoutProjectionError<E>,
    > {
        let mut domains = BTreeMap::new();
        for population in &self.schema.populations {
            for object in &population.objects {
                for variant in &object.variants {
                    for field in &variant.fields {
                        if domains.contains_key(&field.key) {
                            continue;
                        }
                        meter().map_err(PackedLayoutProjectionError::Meter)?;
                        let domain = field
                            .value
                            .native_domain(&field.key, bounds, storage, 0, meter)?;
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
        let mut packed_populations = fallible_vec(populations.len())?;
        let mut bit_len = 0usize;
        for population in populations {
            meter().map_err(PackedLayoutBuildError::Meter)?;
            let Some(object_keys) = universes.get(&population.key) else {
                return Ok(None);
            };
            let mut objects = fallible_vec(object_keys.len())?;
            for object_key in object_keys {
                meter().map_err(PackedLayoutBuildError::Meter)?;
                let mut variants = fallible_vec(population.member_types.len())?;
                for type_identity in &population.member_types {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    let Some(declared) = fields.get(type_identity) else {
                        return Ok(None);
                    };
                    let mut packed_fields = fallible_vec(declared.len())?;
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
        let row_bytes = packed_word_count(bit_len)
            .and_then(|words| words.checked_mul(8))
            .ok_or_else(|| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: usize::MAX,
                })
            })?;
        let schema_id = NEXT_PACKED_SCHEMA
            .fetch_update(
                std::sync::atomic::Ordering::Relaxed,
                std::sync::atomic::Ordering::Relaxed,
                |next| next.checked_add(1),
            )
            .map_err(|_| Stop::Physical(PhysicalStop::Allocation { requested_bytes: 0 }))?;
        let mut population_references = BTreeMap::new();
        for reference in references.values().flatten() {
            let original = reference.object_type().original();
            let object_key = reference.object().as_str();
            let mut owner = None;
            let mut owner_count = 0usize;
            for population in populations {
                let member_type = population.member_types.iter().any(|member_type| {
                    member_type.package == original.package() && member_type.node == original.node()
                });
                let member_key = universes
                    .get(&population.key)
                    .is_some_and(|keys| keys.iter().any(|key| key == object_key));
                if member_type && member_key {
                    owner = Some(population.key.clone());
                    owner_count = owner_count.saturating_add(1);
                }
            }
            if owner_count == 1 {
                if let Some(owner) = owner {
                    population_references
                        .entry(owner)
                        .or_insert_with(Vec::new)
                        .push(reference.clone());
                }
            }
        }
        let schema = SharedArc::try_new(PackedSchema {
            populations: packed_populations,
            population_references,
            row: RowSchema::new(RowSchemaId(u128::from(schema_id)), row_bytes, bit_len),
            bit_len,
        })
        .map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: std::mem::size_of::<PackedSchema>(),
            })
        })?;
        let rows = ModelRowArena::try_new().map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: ModelRowArena::one_row_storage_bytes(0),
            })
        })?;
        Ok(Some(Self {
            schema,
            rows,
            probe: None,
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
    /// The kernel stop of reserving the packed row or its value representation.
    #[implements("FR-101-AC-21")]
    pub fn pack(
        &self,
        state: &ModelState,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<PackedModelState>, Stop> {
        self.pack_with_policy(state, bounds, storage, false)
    }

    /// Pack a state for an installed native provider, preserving resource
    /// stops instead of treating them as a reference packing fallback.
    pub fn pack_strict(
        &self,
        state: &ModelState,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<PackedModelState>, Stop> {
        self.pack_with_policy(state, bounds, storage, true)
    }

    fn pack_with_policy(
        &self,
        state: &ModelState,
        bounds: &Bounds,
        storage: &StorageBudget,
        strict: bool,
    ) -> Result<Option<PackedModelState>, Stop> {
        if !state.extents.is_empty() || state.populations.len() != self.schema.populations.len() {
            return Ok(None);
        }
        let byte_len = packed_word_count(self.schema.bit_len)
            .and_then(|words| words.checked_mul(8))
            .ok_or_else(|| {
                Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: usize::MAX,
                })
            })?;
        bounds.poll()?;
        let reserve_row = |bytes: usize| storage.reserve(u64::try_from(bytes).unwrap_or(u64::MAX));
        let lease_bytes = ModelRowArena::one_row_storage_bytes(byte_len);
        let lease = match reserve_row(lease_bytes) {
            Ok(lease) => lease,
            Err(Stop::Cancelled { cause }) => return Err(Stop::Cancelled { cause }),
            Err(stop) if strict => return Err(stop),
            Err(_) => match reserve_row(byte_len) {
                Ok(lease) => lease,
                Err(Stop::Cancelled { cause }) => return Err(Stop::Cancelled { cause }),
                Err(stop) if strict => return Err(stop),
                Err(_) => return Ok(None),
            },
        };
        let Some(writer) = self.encode_row(state, bounds, storage, strict)? else {
            return Ok(None);
        };
        let id = match self.rows.intern_owned_leased(writer.bytes, lease) {
            Ok(id) => id,
            Err(ModelRowError::Allocation) if strict => {
                return Err(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: byte_len,
                }))
            }
            Err(ModelRowError::Allocation) => return Ok(None),
            Err(
                ModelRowError::OffsetOverflow
                | ModelRowError::ReferenceOverflow
                | ModelRowError::WrongOwner
                | ModelRowError::UnknownRow
                | ModelRowError::EmptyTile
                | ModelRowError::InsufficientLease
                | ModelRowError::InvalidSchema
                | ModelRowError::InvalidLength
                | ModelRowError::NonCanonicalPadding
                | ModelRowError::WrongSchema,
            ) => return Ok(None),
        };
        Ok(Some(PackedModelState {
            _rows: self.rows.clone(),
            id,
            schema: SharedArc::clone(&self.schema),
        }))
    }

    /// The scalar route needs only the root word. Do not intern a temporary
    /// row or turn a failed reservation into an unsupported model.
    #[implements("FR-1070-AC-1")]
    pub(super) fn scalar_root(
        &self,
        state: &ModelState,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<u64>, Stop> {
        if self.packed_row_bytes() != 8
            || !state.extents.is_empty()
            || state.populations.len() != self.schema.populations.len()
        {
            return Ok(None);
        }
        bounds.poll()?;
        let _lease = storage.reserve(8)?;
        let Some(writer) = self.encode_row(state, bounds, storage, true)? else {
            return Ok(None);
        };
        Ok(writer
            .bytes
            .as_slice()
            .try_into()
            .ok()
            .map(u64::from_le_bytes))
    }

    #[implements("FR-101-AC-21", "FR-1070-AC-1")]
    fn encode_row(
        &self,
        state: &ModelState,
        bounds: &Bounds,
        storage: &StorageBudget,
        strict: bool,
    ) -> Result<Option<BitWriter>, Stop> {
        let Ok(mut writer) = BitWriter::with_capacity(self.schema.bit_len) else {
            if strict {
                return Err(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: self.packed_row_bytes(),
                }));
            }
            return Ok(None);
        };
        for population in &self.schema.populations {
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
                            match field.value.pack(value, &mut writer, bounds, storage) {
                                Ok(Some(())) => {}
                                Ok(None) => return Ok(None),
                                Err(Stop::Cancelled { cause }) => {
                                    return Err(Stop::Cancelled { cause });
                                }
                                Err(stop) if strict => return Err(stop),
                                Err(_) => return Ok(None),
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
                .schema
                .populations
                .iter()
                .any(|population| population.key == *key)
        }) || writer.bit_len != self.schema.bit_len
        {
            return Ok(None);
        }
        if writer.failed {
            return Ok(None);
        }
        Ok(Some(writer))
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
        if self.schema != packed.schema {
            return Ok(None);
        }
        match packed._rows.with_row(&packed.id, |bytes| {
            self.unpack_bytes(bytes, bounds, storage)
        }) {
            Ok(restored) => restored,
            Err(_) => Ok(None),
        }
    }

    pub(super) fn unpack_bytes(
        &self,
        bytes: &[u8],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ModelState>, Stop> {
        if let Some(probe) = self.probe.as_ref().and_then(std::sync::Weak::upgrade) {
            probe.row_unpacked();
        }
        let Some(mut reader) = BitReader::new(bytes, self.schema.bit_len) else {
            return Ok(None);
        };
        let mut populations = BTreeMap::new();
        for population in &self.schema.populations {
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
        Ok(
            (reader.bit_index == self.schema.bit_len).then_some(ModelState {
                populations,
                extents: Vec::new(),
            }),
        )
    }
}

impl PackedSchema {
    #[implements("FR-101-AC-22")]
    fn estimated_resident_bytes(&self) -> usize {
        let mut bytes = std::mem::size_of::<Self>().saturating_add(
            self.populations
                .capacity()
                .saturating_mul(std::mem::size_of::<PackedPopulation>()),
        );
        for population in &self.populations {
            bytes = bytes
                .saturating_add(declaration_text_bytes(&population.key))
                .saturating_add(
                    population
                        .objects
                        .capacity()
                        .saturating_mul(std::mem::size_of::<PackedObject>()),
                );
            for object in &population.objects {
                bytes = bytes.saturating_add(object.key.capacity()).saturating_add(
                    object
                        .variants
                        .capacity()
                        .saturating_mul(std::mem::size_of::<PackedObjectType>()),
                );
                for variant in &object.variants {
                    bytes = bytes
                        .saturating_add(declaration_text_bytes(&variant.identity))
                        .saturating_add(
                            variant
                                .fields
                                .capacity()
                                .saturating_mul(std::mem::size_of::<PackedField>()),
                        );
                    for field in &variant.fields {
                        bytes = bytes
                            .saturating_add(declaration_text_bytes(&field.key))
                            .saturating_add(field.value.estimated_extra_resident_bytes());
                    }
                }
            }
        }
        bytes
    }
}

fn declaration_text_bytes(key: &DeclarationKey) -> usize {
    key.package.capacity().saturating_add(key.node.capacity())
}

#[implements("FR-101-AC-21")]
fn fallible_vec<T>(capacity: usize) -> Result<Vec<T>, Stop> {
    let mut values = Vec::new();
    values.try_reserve_exact(capacity).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: capacity.saturating_mul(std::mem::size_of::<T>()),
        })
    })?;
    Ok(values)
}

fn fallible_string(value: &str) -> Result<String, Stop> {
    let mut copied = String::new();
    copied.try_reserve_exact(value.len()).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: value.len(),
        })
    })?;
    copied.push_str(value);
    Ok(copied)
}

fn fallible_declaration_key(key: &DeclarationKey) -> Result<DeclarationKey, Stop> {
    Ok(DeclarationKey {
        package: fallible_string(&key.package)?,
        node: fallible_string(&key.node)?,
    })
}

/// The result of one kernel operation, with its stop as the error.
fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

fn unsupported_native_field<E>(
    value: &PackedValueType,
    field: &DeclarationKey,
) -> Result<PackedLayoutProjectionError<E>, Stop> {
    use super::native_ir::NativeIrUnsupported;
    let kind = match value {
        PackedValueType::Collection {
            kind: CollectionKind::Sequence,
            ..
        } => NativeIrUnsupported::Sequence,
        PackedValueType::Collection { .. } => NativeIrUnsupported::Set,
        PackedValueType::Map { .. } => NativeIrUnsupported::Map,
        _ => NativeIrUnsupported::ValueShape,
    };
    Ok(PackedLayoutProjectionError::Unsupported {
        field: fallible_declaration_key(field)?,
        kind,
    })
}

impl PackedValueType {
    fn supports_exact_key(&self) -> bool {
        match self {
            Self::Boolean | Self::Integer { .. } | Self::Enum { .. } | Self::Reference { .. } => {
                true
            }
            Self::Option { payload, .. } => payload.supports_exact_key(),
            Self::Collection { element, .. } => element.supports_exact_key(),
            Self::Binary64 => true,
            Self::Map { key, value, .. } => key.supports_exact_key() && value.supports_exact_key(),
        }
    }

    #[implements("FR-101-AC-21")]
    fn try_shared(value: Self) -> Result<SharedArc<Self>, Stop> {
        SharedArc::try_new(value).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: std::mem::size_of::<Self>(),
            })
        })
    }

    #[implements("FR-101-AC-22")]
    fn estimated_resident_bytes(&self) -> usize {
        let inline = std::mem::size_of::<Self>();
        match self {
            Self::Boolean | Self::Binary64 => inline,
            Self::Integer { .. } => {
                inline.saturating_add(storage_box_allocation_bytes::<Integer>().saturating_mul(2))
            }
            Self::Enum { variants, .. } => inline.saturating_add(
                variants
                    .capacity()
                    .saturating_mul(std::mem::size_of::<filament_exact::VariantId>()),
            ),
            Self::Reference { references, .. } => inline.saturating_add(
                references
                    .capacity()
                    .saturating_mul(std::mem::size_of::<ObjectReference>()),
            ),
            Self::Option {
                payload,
                payload_type,
            } => inline
                .saturating_add(payload.estimated_resident_bytes())
                .saturating_add(2 * std::mem::size_of::<usize>())
                .saturating_add(std::mem::size_of_val(&**payload_type))
                .saturating_add(2 * std::mem::size_of::<usize>()),
            Self::Collection {
                element,
                collection_type,
                ..
            } => inline
                .saturating_add(element.estimated_resident_bytes())
                .saturating_add(2 * std::mem::size_of::<usize>())
                .saturating_add(std::mem::size_of_val(&**collection_type))
                .saturating_add(2 * std::mem::size_of::<usize>()),
            Self::Map {
                key,
                value,
                map_type,
                ..
            } => inline
                .saturating_add(key.estimated_resident_bytes())
                .saturating_add(2 * std::mem::size_of::<usize>())
                .saturating_add(value.estimated_resident_bytes())
                .saturating_add(2 * std::mem::size_of::<usize>())
                .saturating_add(std::mem::size_of_val(&**map_type))
                .saturating_add(2 * std::mem::size_of::<usize>()),
        }
    }

    fn estimated_extra_resident_bytes(&self) -> usize {
        self.estimated_resident_bytes()
            .saturating_sub(std::mem::size_of::<Self>())
    }

    fn view_code_metered<E>(
        &self,
        field: &DeclarationKey,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<PackedValueCode, PackedLayoutProjectionError<E>> {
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
                let mut copied = fallible_vec(variants.len())?;
                for variant in variants {
                    meter().map_err(PackedLayoutProjectionError::Meter)?;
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
                let mut copied = fallible_vec(references.len())?;
                for reference in references {
                    meter().map_err(PackedLayoutProjectionError::Meter)?;
                    copied.push(reference.clone());
                }
                Ok(PackedValueCode::Reference {
                    target: target.clone(),
                    references: copied,
                    width: *bits,
                })
            }
            Self::Option { payload, .. } => {
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                let payload = payload.view_code_metered(field, meter)?;
                let payload = SharedArc::try_new(payload).map_err(|_| {
                    PackedLayoutProjectionError::Model(Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: std::mem::size_of::<PackedValueCode>(),
                    }))
                })?;
                Ok(PackedValueCode::Option { payload })
            }
            Self::Collection { .. } | Self::Map { .. } => {
                Err(unsupported_native_field(self, field)?)
            }
        }
    }

    fn native_domain<E>(
        &self,
        field: &DeclarationKey,
        bounds: &Bounds,
        storage: &StorageBudget,
        depth: u8,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<super::native_ir::NativeValueDomain, PackedLayoutProjectionError<E>> {
        use super::native_ir::{NativeReferenceIdentity as Ref, NativeValueDomain as Domain};
        Ok(match self {
            Self::Boolean => Domain::Boolean,
            Self::Binary64 => Domain::Binary64,
            Self::Integer { lower, upper, .. } => {
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                let lower_text = lower
                    .to_decimal_text(bounds, storage)
                    .map_err(PackedLayoutProjectionError::Model)?;
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                let lower_value = lower
                    .checked_copy(bounds, storage)
                    .map_err(PackedLayoutProjectionError::Model)?;
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                let upper_text = upper
                    .to_decimal_text(bounds, storage)
                    .map_err(PackedLayoutProjectionError::Model)?;
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                let upper_value = upper
                    .checked_copy(bounds, storage)
                    .map_err(PackedLayoutProjectionError::Model)?;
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
                    meter().map_err(PackedLayoutProjectionError::Meter)?;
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
                    meter().map_err(PackedLayoutProjectionError::Meter)?;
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
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                Domain::Optional {
                    inner: Box::new(payload.native_domain(
                        field,
                        bounds,
                        storage,
                        depth.saturating_add(1),
                        meter,
                    )?),
                    depth: depth.saturating_add(1),
                }
            }
            Self::Collection { .. } | Self::Map { .. } => {
                return Err(unsupported_native_field(self, field)?);
            }
        })
    }

    #[cfg(test)]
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
                let mut variants = fallible_vec(shape.variants().count())?;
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
                let mut copied = fallible_vec(source.len())?;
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
                )?
                else {
                    return Ok(None);
                };
                meter().map_err(PackedLayoutBuildError::Meter)?;
                Some(Self::Option {
                    payload: Self::try_shared(inner)?,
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
            ValueType::Collection(collection) => {
                let Some(bound) = collection.bound() else {
                    return Ok(None);
                };
                let (minimum, maximum) = (bound.minimum(), bound.maximum());
                let Some(length_bits) = maximum.checked_add(1).and_then(bits_for_u64) else {
                    return Ok(None);
                };
                let Some(element) = Self::new_metered(
                    collection.element(),
                    references,
                    binary64,
                    depth + 1,
                    bounds,
                    storage,
                    meter,
                )?
                else {
                    return Ok(None);
                };
                Some(Self::Collection {
                    kind: collection.kind(),
                    minimum,
                    maximum,
                    length_bits,
                    element: Self::try_shared(element)?,
                    collection_type: StorageBox::admitted(
                        collection.checked_copy(bounds, storage)?,
                        bounds,
                        storage,
                    )?,
                })
            }
            ValueType::Map(map) => {
                let Some(bound) = map.bound() else {
                    return Ok(None);
                };
                let (minimum, maximum) = (bound.minimum(), bound.maximum());
                let Some(length_bits) = maximum.checked_add(1).and_then(bits_for_u64) else {
                    return Ok(None);
                };
                let Some(key) = Self::new_metered(
                    map.key(),
                    references,
                    binary64,
                    depth + 1,
                    bounds,
                    storage,
                    meter,
                )?
                else {
                    return Ok(None);
                };
                let Some(value) = Self::new_metered(
                    map.values(),
                    references,
                    binary64,
                    depth + 1,
                    bounds,
                    storage,
                    meter,
                )?
                else {
                    return Ok(None);
                };
                Some(Self::Map {
                    minimum,
                    maximum,
                    length_bits,
                    key: Self::try_shared(key)?,
                    value: Self::try_shared(value)?,
                    map_type: StorageBox::admitted(
                        map.checked_copy(bounds, storage)?,
                        bounds,
                        storage,
                    )?,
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
            Self::Collection {
                maximum,
                length_bits,
                element,
                ..
            } => usize::try_from(*maximum)
                .ok()?
                .checked_mul(element.bit_len()?)?
                .checked_add(usize::from(*length_bits))?,
            Self::Map {
                maximum,
                length_bits,
                key,
                value,
                ..
            } => usize::try_from(*maximum)
                .ok()?
                .checked_mul(key.bit_len()?.checked_add(value.bit_len()?)?)?
                .checked_add(usize::from(*length_bits))?,
        })
    }

    fn validate_bits(
        &self,
        reader: &mut BitReader<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<()>, Stop> {
        self.validate_bits_with_storage(reader, bounds, Some(storage))
    }

    fn validate_bits_unbudgeted(
        &self,
        reader: &mut BitReader<'_>,
        bounds: &Bounds,
    ) -> Result<Option<()>, Stop> {
        self.validate_bits_with_storage(reader, bounds, None)
    }

    fn validate_bits_with_storage(
        &self,
        reader: &mut BitReader<'_>,
        bounds: &Bounds,
        storage: Option<&StorageBudget>,
    ) -> Result<Option<()>, Stop> {
        Ok(match self {
            Self::Boolean => reader.read_bit().map(|_| ()),
            Self::Binary64 => reader.read(64).map(|_| ()),
            Self::Integer { lower, upper, bits } => {
                let Some(offset) = reader.read(*bits) else {
                    return Ok(None);
                };
                let distance = if let Some(storage) = storage {
                    completed(evaluate_integer_arithmetic(
                        IntegerArithmetic::Subtract(upper, lower),
                        None,
                        bounds,
                        storage,
                    ))?
                } else {
                    bounds.poll()?;
                    upper.sub(lower)
                };
                distance
                    .to_u64()
                    .filter(|maximum| offset <= *maximum)
                    .map(|_| ())
            }
            Self::Enum { variants, bits, .. } => reader
                .read(*bits)
                .and_then(|ordinal| usize::try_from(ordinal).ok())
                .filter(|ordinal| *ordinal < variants.len())
                .map(|_| ()),
            Self::Reference {
                references, bits, ..
            } => reader
                .read(*bits)
                .and_then(|ordinal| usize::try_from(ordinal).ok())
                .filter(|ordinal| *ordinal < references.len())
                .map(|_| ()),
            Self::Option { payload, .. } => {
                if let Some(present) = reader.read_bit() {
                    if present {
                        payload.validate_bits_with_storage(reader, bounds, storage)?
                    } else {
                        let Some(payload_bits) = payload.bit_len() else {
                            return Ok(None);
                        };
                        read_zero_bits(reader, payload_bits)
                    }
                } else {
                    None
                }
            }
            Self::Collection {
                kind,
                minimum,
                maximum,
                length_bits,
                element,
                ..
            } => {
                let Some(count) = reader.read(*length_bits) else {
                    return Ok(None);
                };
                let Some(count_usize) = usize::try_from(count).ok() else {
                    return Ok(None);
                };
                let Some(maximum_usize) = usize::try_from(*maximum).ok() else {
                    return Ok(None);
                };
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                let Some(element_bits) = element.bit_len() else {
                    return Ok(None);
                };
                let elements_start = reader.bit_index;
                for index in 0..count_usize {
                    bounds.poll()?;
                    if matches!(kind, CollectionKind::Set | CollectionKind::Bag) && index > 0 {
                        if !element.supports_exact_key() {
                            return Ok(None);
                        }
                        let Some(previous_offset) = (index - 1).checked_mul(element_bits) else {
                            return Ok(None);
                        };
                        let Some(previous_start) = elements_start.checked_add(previous_offset)
                        else {
                            return Ok(None);
                        };
                        let mut previous = BitReader {
                            bytes: reader.bytes,
                            bit_len: reader.bit_len,
                            bit_index: previous_start,
                        };
                        let mut current = BitReader {
                            bytes: reader.bytes,
                            bit_len: reader.bit_len,
                            bit_index: reader.bit_index,
                        };
                        let Some(ordering) =
                            element.compare_bits(&mut previous, &mut current, bounds)?
                        else {
                            return Ok(None);
                        };
                        if ordering.is_gt() || (kind == &CollectionKind::Set && ordering.is_eq()) {
                            return Ok(None);
                        }
                    } else if *kind == CollectionKind::OrderedSet {
                        for previous_index in 0..index {
                            let Some(previous_offset) = previous_index.checked_mul(element_bits)
                            else {
                                return Ok(None);
                            };
                            let Some(previous_start) = elements_start.checked_add(previous_offset)
                            else {
                                return Ok(None);
                            };
                            let Some(equal) = equal_bit_ranges(
                                reader.bytes,
                                previous_start,
                                reader.bit_index,
                                element_bits,
                            ) else {
                                return Ok(None);
                            };
                            if !equal {
                                continue;
                            }
                            return Ok(None);
                        }
                    }
                    if element
                        .validate_bits_with_storage(reader, bounds, storage)?
                        .is_none()
                    {
                        return Ok(None);
                    }
                }
                let unused_bits = maximum_usize
                    .checked_sub(count_usize)
                    .and_then(|unused| unused.checked_mul(element_bits));
                let Some(unused_bits) = unused_bits else {
                    return Ok(None);
                };
                read_zero_bits(reader, unused_bits)
            }
            Self::Map {
                minimum,
                maximum,
                length_bits,
                key,
                value,
                ..
            } => {
                let Some(count) = reader.read(*length_bits) else {
                    return Ok(None);
                };
                let Some(count_usize) = usize::try_from(count).ok() else {
                    return Ok(None);
                };
                let Some(maximum_usize) = usize::try_from(*maximum).ok() else {
                    return Ok(None);
                };
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                let (Some(key_bits), Some(value_bits)) = (key.bit_len(), value.bit_len()) else {
                    return Ok(None);
                };
                let Some(slot_bits) = key_bits.checked_add(value_bits) else {
                    return Ok(None);
                };
                let entries_start = reader.bit_index;
                for index in 0..count_usize {
                    bounds.poll()?;
                    if index > 0 {
                        if !matches!(key.as_ref(), PackedValueType::Binary64)
                            && !key.supports_exact_key()
                        {
                            return Ok(None);
                        }
                        let Some(previous_offset) = (index - 1).checked_mul(slot_bits) else {
                            return Ok(None);
                        };
                        let Some(previous_start) = entries_start.checked_add(previous_offset)
                        else {
                            return Ok(None);
                        };
                        let mut previous = BitReader {
                            bytes: reader.bytes,
                            bit_len: reader.bit_len,
                            bit_index: previous_start,
                        };
                        let mut current = BitReader {
                            bytes: reader.bytes,
                            bit_len: reader.bit_len,
                            bit_index: reader.bit_index,
                        };
                        if key.compare_bits(&mut previous, &mut current, bounds)?
                            != Some(Ordering::Less)
                        {
                            return Ok(None);
                        }
                    }
                    if key
                        .validate_bits_with_storage(reader, bounds, storage)?
                        .is_none()
                        || value
                            .validate_bits_with_storage(reader, bounds, storage)?
                            .is_none()
                    {
                        return Ok(None);
                    }
                }
                let unused_bits = maximum_usize
                    .checked_sub(count_usize)
                    .and_then(|unused| unused.checked_mul(slot_bits));
                let Some(unused_bits) = unused_bits else {
                    return Ok(None);
                };
                read_zero_bits(reader, unused_bits)
            }
        })
    }

    fn compare_bits(
        &self,
        left: &mut BitReader<'_>,
        right: &mut BitReader<'_>,
        bounds: &Bounds,
    ) -> Result<Option<Ordering>, Stop> {
        let left_start = left.bit_index;
        let right_start = right.bit_index;
        let ordering = match self {
            Self::Boolean => left
                .read_bit()
                .zip(right.read_bit())
                .map(|(left, right)| left.cmp(&right)),
            Self::Binary64 => left.read(64).zip(right.read(64)).map(|(left, right)| {
                IeeeValue::binary64(left)
                    .total_order_key()
                    .cmp(&IeeeValue::binary64(right).total_order_key())
            }),
            Self::Integer { bits, .. } => left
                .read(*bits)
                .zip(right.read(*bits))
                .map(|(left, right)| left.cmp(&right)),
            Self::Enum { variants, bits, .. } => {
                let left = left.read(*bits).and_then(|rank| usize::try_from(rank).ok());
                let right = right
                    .read(*bits)
                    .and_then(|rank| usize::try_from(rank).ok());
                left.zip(right).and_then(|(left, right)| {
                    variants.get(left)?;
                    variants.get(right)?;
                    // Exact orders admitted enum keys by their declared rank.
                    Some(left.cmp(&right))
                })
            }
            Self::Reference {
                references, bits, ..
            } => {
                let left = left.read(*bits).and_then(|rank| usize::try_from(rank).ok());
                let right = right
                    .read(*bits)
                    .and_then(|rank| usize::try_from(rank).ok());
                left.zip(right)
                    .and_then(|(left, right)| Some((references.get(left)?, references.get(right)?)))
                    .map(|(left, right)| left.cmp(right))
            }
            Self::Option { payload, .. } => {
                let (Some(left_present), Some(right_present)) = (left.read_bit(), right.read_bit())
                else {
                    return Ok(None);
                };
                match (left_present, right_present) {
                    (false, false) => Some(Ordering::Equal),
                    (false, true) => Some(Ordering::Less),
                    (true, false) => Some(Ordering::Greater),
                    (true, true) => payload.compare_bits(left, right, bounds)?,
                }
            }
            Self::Collection {
                minimum,
                maximum,
                length_bits,
                element,
                ..
            } => {
                let (Some(left_count), Some(right_count)) =
                    (left.read(*length_bits), right.read(*length_bits))
                else {
                    return Ok(None);
                };
                if left_count < *minimum
                    || right_count < *minimum
                    || left_count > *maximum
                    || right_count > *maximum
                {
                    return Ok(None);
                }
                let common = left_count.min(right_count);
                let Ok(common) = usize::try_from(common) else {
                    return Ok(None);
                };
                let mut ordering = Ordering::Equal;
                for _ in 0..common {
                    bounds.poll()?;
                    match element.compare_bits(left, right, bounds)? {
                        Some(Ordering::Equal) => {}
                        Some(found) => {
                            ordering = found;
                            break;
                        }
                        None => return Ok(None),
                    }
                }
                if ordering.is_eq() {
                    Some(left_count.cmp(&right_count))
                } else {
                    Some(ordering)
                }
            }
            Self::Map {
                minimum,
                maximum,
                length_bits,
                key,
                value,
                ..
            } => {
                let (Some(left_count), Some(right_count)) =
                    (left.read(*length_bits), right.read(*length_bits))
                else {
                    return Ok(None);
                };
                if left_count < *minimum
                    || right_count < *minimum
                    || left_count > *maximum
                    || right_count > *maximum
                {
                    return Ok(None);
                }
                let common = usize::try_from(left_count.min(right_count)).ok();
                let Some(common) = common else {
                    return Ok(None);
                };
                let mut ordering = Ordering::Equal;
                for _ in 0..common {
                    bounds.poll()?;
                    match key.compare_bits(left, right, bounds)? {
                        Some(Ordering::Equal) => {}
                        Some(found) => {
                            ordering = found;
                            break;
                        }
                        None => return Ok(None),
                    }
                    match value.compare_bits(left, right, bounds)? {
                        Some(Ordering::Equal) => {}
                        Some(found) => {
                            ordering = found;
                            break;
                        }
                        None => return Ok(None),
                    }
                }
                if ordering.is_eq() {
                    Some(left_count.cmp(&right_count))
                } else {
                    Some(ordering)
                }
            }
        };
        if ordering.is_some() {
            let Some(width) = self.bit_len() else {
                return Ok(None);
            };
            let Some(left_end) = left_start.checked_add(width) else {
                return Ok(None);
            };
            let Some(right_end) = right_start.checked_add(width) else {
                return Ok(None);
            };
            if left_end > left.bit_len || right_end > right.bit_len {
                return Ok(None);
            }
            left.bit_index = left_end;
            right.bit_index = right_end;
        }
        Ok(ordering)
    }

    /// Write `value`; `None` when it lies outside this type.
    fn pack(
        &self,
        value: &Value,
        writer: &mut BitWriter,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<()>, Stop> {
        self.pack_with_storage(value, writer, bounds, Some(storage))
    }

    fn pack_unbudgeted(
        &self,
        value: &Value,
        writer: &mut BitWriter,
        bounds: &Bounds,
    ) -> Result<Option<()>, Stop> {
        self.pack_with_storage(value, writer, bounds, None)
    }

    fn pack_with_storage(
        &self,
        value: &Value,
        writer: &mut BitWriter,
        bounds: &Bounds,
        storage: Option<&StorageBudget>,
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
                let offset = if let Some(storage) = storage {
                    completed(evaluate_integer_arithmetic(
                        IntegerArithmetic::Subtract(value, lower),
                        None,
                        bounds,
                        storage,
                    ))?
                } else {
                    bounds.poll()?;
                    value.sub(lower)
                };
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
            (
                Self::Option {
                    payload,
                    payload_type,
                },
                Value::Option(value),
            ) if value.payload_type() == &**payload_type => match value.payload() {
                Some(value) => {
                    writer.write_bit(true);
                    return payload.pack_with_storage(value, writer, bounds, storage);
                }
                None => {
                    writer.write_bit(false);
                    writer.write_zeroes(payload.bit_len().expect("validated option payload"));
                }
            },
            (
                Self::Collection {
                    kind,
                    minimum,
                    maximum,
                    length_bits,
                    element,
                    collection_type,
                },
                Value::Collection(value),
            ) if value.collection_type() == &**collection_type
                && value.collection_type().kind() == *kind =>
            {
                let count = u64::try_from(value.elements().len()).unwrap_or(u64::MAX);
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                writer.write(count, *length_bits);
                for item in value.elements() {
                    bounds.poll()?;
                    if element
                        .pack_with_storage(item, writer, bounds, storage)?
                        .is_none()
                    {
                        return Ok(None);
                    }
                }
                let Some(padding) = usize::try_from(*maximum)
                    .ok()
                    .and_then(|maximum| maximum.checked_sub(value.elements().len()))
                    .and_then(|unused| unused.checked_mul(element.bit_len()?))
                else {
                    return Ok(None);
                };
                writer.write_zeroes(padding);
            }
            (
                Self::Map {
                    minimum,
                    maximum,
                    length_bits,
                    key,
                    value: item_type,
                    map_type,
                },
                Value::Map(value),
            ) if value.map_type() == &**map_type => {
                let count = u64::try_from(value.entries().len()).unwrap_or(u64::MAX);
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                let mut ordered = Vec::<usize>::new();
                let order_bytes = value
                    .entries()
                    .len()
                    .checked_mul(std::mem::size_of::<usize>());
                let _order_lease = match (storage, order_bytes) {
                    (Some(storage), Some(order_bytes)) => {
                        match storage.reserve(filament_exact::length_amount(order_bytes)) {
                            Ok(lease) => Some(lease),
                            Err(_) => return Ok(None),
                        }
                    }
                    (Some(_), None) => return Ok(None),
                    (None, _) => None,
                };
                if ordered.try_reserve_exact(value.entries().len()).is_err() {
                    return Ok(None);
                }
                if let Some(storage) = storage {
                    for index in 0..value.entries().len() {
                        bounds.poll()?;
                        let mut insert_at = ordered.len();
                        for (position, prior) in ordered.iter().copied().enumerate() {
                            let Some(order) = compare_packed_map_keys(
                                &value.entries()[index].0,
                                &value.entries()[prior].0,
                                bounds,
                                storage,
                            )?
                            else {
                                return Ok(None);
                            };
                            if order == Ordering::Equal {
                                return Ok(None);
                            }
                            if order == Ordering::Less {
                                insert_at = position;
                                break;
                            }
                        }
                        ordered.insert(insert_at, index);
                    }
                } else {
                    for index in 0..value.entries().len() {
                        bounds.poll()?;
                        ordered.push(index);
                    }
                }
                writer.write(count, *length_bits);
                for index in ordered {
                    bounds.poll()?;
                    let (entry_key, entry_value) = &value.entries()[index];
                    match key.pack_with_storage(entry_key, writer, bounds, storage) {
                        Ok(Some(())) => {}
                        Ok(None) => return Ok(None),
                        Err(Stop::Cancelled { cause }) => {
                            return Err(Stop::Cancelled { cause });
                        }
                        Err(_) => return Ok(None),
                    }
                    match item_type.pack_with_storage(entry_value, writer, bounds, storage) {
                        Ok(Some(())) => {}
                        Ok(None) => return Ok(None),
                        Err(Stop::Cancelled { cause }) => {
                            return Err(Stop::Cancelled { cause });
                        }
                        Err(_) => return Ok(None),
                    }
                }
                let Some(padding) = usize::try_from(*maximum)
                    .ok()
                    .and_then(|maximum| maximum.checked_sub(value.entries().len()))
                    .and_then(|unused| {
                        key.bit_len()?
                            .checked_add(item_type.bit_len()?)?
                            .checked_mul(unused)
                    })
                else {
                    return Ok(None);
                };
                writer.write_zeroes(padding);
            }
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
            Self::Integer { lower, upper, bits } => {
                let Some(offset) = reader.read(*bits) else {
                    return Ok(None);
                };
                let value = completed(evaluate_integer_arithmetic(
                    IntegerArithmetic::Add(lower, &Integer::from(offset)),
                    None,
                    bounds,
                    storage,
                ))?;
                if value > **upper {
                    return Ok(None);
                }
                Some(Value::Integer(value))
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
            Self::Collection {
                minimum,
                maximum,
                length_bits,
                element,
                collection_type,
                ..
            } => {
                let Some(count) = reader.read(*length_bits) else {
                    return Ok(None);
                };
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                let Ok(count_usize) = usize::try_from(count) else {
                    return Ok(None);
                };
                let Ok(maximum_usize) = usize::try_from(*maximum) else {
                    return Ok(None);
                };
                let scratch_bytes = count_usize
                    .checked_mul(std::mem::size_of::<Value>())
                    .ok_or_else(|| {
                        Stop::Physical(filament_exact::PhysicalStop::Allocation {
                            requested_bytes: usize::MAX,
                        })
                    })?;
                let _scratch_lease =
                    storage.reserve(filament_exact::length_amount(scratch_bytes))?;
                let mut elements = Vec::new();
                if elements.try_reserve_exact(count_usize).is_err() {
                    return Err(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                        requested_bytes: count_usize.saturating_mul(std::mem::size_of::<Value>()),
                    }));
                }
                for _ in 0..count_usize {
                    bounds.poll()?;
                    let Some(value) = element.unpack(reader, bounds, storage)? else {
                        return Ok(None);
                    };
                    elements.push(value);
                }
                let Some(padding) = maximum_usize
                    .checked_sub(count_usize)
                    .and_then(|unused| unused.checked_mul(element.bit_len()?))
                else {
                    return Ok(None);
                };
                if reader.skip(padding).is_none() {
                    return Ok(None);
                }
                // The constructor funds and retains this same Vec capacity.
                // Release its temporary decode lease before that admission.
                drop(_scratch_lease);
                Some(completed(form_collection(
                    collection_type,
                    elements,
                    bounds,
                    storage,
                ))?)
            }
            Self::Map {
                minimum,
                maximum,
                length_bits,
                key,
                value,
                map_type,
            } => {
                let Some(count) = reader.read(*length_bits) else {
                    return Ok(None);
                };
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                let Ok(count_usize) = usize::try_from(count) else {
                    return Ok(None);
                };
                let Ok(maximum_usize) = usize::try_from(*maximum) else {
                    return Ok(None);
                };
                let scratch_bytes = count_usize
                    .checked_mul(std::mem::size_of::<(Value, Value)>())
                    .ok_or_else(|| {
                        Stop::Physical(filament_exact::PhysicalStop::Allocation {
                            requested_bytes: usize::MAX,
                        })
                    })?;
                let _scratch_lease =
                    storage.reserve(filament_exact::length_amount(scratch_bytes))?;
                let mut entries = Vec::new();
                if entries.try_reserve_exact(count_usize).is_err() {
                    return Err(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                        requested_bytes: count_usize
                            .saturating_mul(std::mem::size_of::<(Value, Value)>()),
                    }));
                }
                for _ in 0..count_usize {
                    bounds.poll()?;
                    let Some(entry_key) = key.unpack(reader, bounds, storage)? else {
                        return Ok(None);
                    };
                    let Some(entry_value) = value.unpack(reader, bounds, storage)? else {
                        return Ok(None);
                    };
                    entries.push((entry_key, entry_value));
                }
                let Some(padding) = maximum_usize.checked_sub(count_usize).and_then(|unused| {
                    key.bit_len()?
                        .checked_add(value.bit_len()?)?
                        .checked_mul(unused)
                }) else {
                    return Ok(None);
                };
                if reader.skip(padding).is_none() {
                    return Ok(None);
                }
                // The constructor funds and retains this same Vec capacity.
                // Release its temporary decode lease before that admission.
                let map_type = map_type.checked_copy(bounds, storage)?;
                drop(_scratch_lease);
                Some(from_admitted_map(map_type, entries, bounds, storage)?)
            }
        })
    }
}

fn storage_box_allocation_bytes<T>() -> usize {
    let Ok((inner, _)) = std::alloc::Layout::new::<T>().extend(std::alloc::Layout::new::<
        Option<filament_exact::StorageLease>,
    >()) else {
        return usize::MAX;
    };
    let Ok((allocation, _)) =
        std::alloc::Layout::new::<std::sync::atomic::AtomicUsize>().extend(inner.pad_to_align())
    else {
        return usize::MAX;
    };
    allocation.pad_to_align().size()
}

#[implements("FR-101-AC-21")]
fn compare_packed_map_keys(
    left: &Value,
    right: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Ordering>, Stop> {
    if let (Value::Float(left), Value::Float(right)) = (left, right) {
        return Ok(Some(left.total_order_key().cmp(&right.total_order_key())));
    }
    filament_exact::compare_keys(left, right, bounds, storage)
}

/// Count full words needed by a row whose padded bit length fits the owner.
#[implements("FR-101-AC-21")]
pub(super) fn packed_word_count(bit_len: usize) -> Option<usize> {
    bit_len.checked_add(63).map(|rounded| rounded / 64)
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
    bit_capacity: usize,
    failed: bool,
}

fn read_row_bit(bytes: &[u8], bit: usize) -> Option<bool> {
    let byte = *bytes.get(bit / 8)?;
    Some(byte & (1 << (bit % 8)) != 0)
}

fn equal_bit_ranges(bytes: &[u8], left: usize, right: usize, len: usize) -> Option<bool> {
    for offset in 0..len {
        let left_bit = left.checked_add(offset)?;
        let right_bit = right.checked_add(offset)?;
        if read_row_bit(bytes, left_bit)? != read_row_bit(bytes, right_bit)? {
            return Some(false);
        }
    }
    Some(true)
}

fn read_row_bits(bytes: &[u8], start: usize, width: u8) -> Option<u64> {
    let mut value = 0_u64;
    for offset in 0..usize::from(width) {
        if read_row_bit(bytes, start.checked_add(offset)?)? {
            value |= 1_u64.checked_shl(u32::try_from(offset).ok()?)?;
        }
    }
    Some(value)
}

fn set_row_bit(bytes: &mut [u8], bit: usize, value: bool) -> Option<()> {
    let byte = bytes.get_mut(bit / 8)?;
    let mask = 1_u8.checked_shl(u32::try_from(bit % 8).ok()?)?;
    if value {
        *byte |= mask;
    } else {
        *byte &= !mask;
    }
    Some(())
}

fn set_row_bits(bytes: &mut [u8], start: usize, width: u8, value: u64) -> Option<()> {
    for offset in 0..usize::from(width) {
        let bit = value & (1_u64.checked_shl(u32::try_from(offset).ok()?)?) != 0;
        set_row_bit(bytes, start.checked_add(offset)?, bit)?;
    }
    Some(())
}

fn zero_row_bits(bytes: &mut [u8], start: usize, width: usize) -> Option<()> {
    for offset in 0..width {
        set_row_bit(bytes, start.checked_add(offset)?, false)?;
    }
    Some(())
}

fn set_row_bit_slice(bytes: &mut [u8], start: usize, source: &[u8], width: usize) -> Option<()> {
    for offset in 0..width {
        let source_bit = read_row_bit(source, offset)?;
        set_row_bit(bytes, start.checked_add(offset)?, source_bit)?;
    }
    Some(())
}

impl BitWriter {
    #[implements("FR-101-AC-21")]
    fn with_capacity(bit_capacity: usize) -> Result<Self, ()> {
        let byte_len = packed_word_count(bit_capacity)
            .and_then(|words| words.checked_mul(8))
            .ok_or(())?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(byte_len).map_err(|_| ())?;
        bytes.resize(byte_len, 0);
        Ok(Self {
            bytes,
            bit_len: 0,
            bit_capacity,
            failed: false,
        })
    }

    #[implements("FR-101-AC-21")]
    fn write_bit(&mut self, value: bool) {
        self.write(u64::from(value), 1);
    }

    #[implements("FR-101-AC-21")]
    fn write(&mut self, mut value: u64, bits: u8) {
        let mut remaining = usize::from(bits);
        while remaining > 0 {
            let word_index = self.bit_len / 64;
            let bit_offset = self.bit_len % 64;
            let count = remaining.min(64 - bit_offset);
            let Some(next_bit_len) = self.bit_len.checked_add(count) else {
                self.failed = true;
                return;
            };
            if next_bit_len > self.bit_capacity {
                self.failed = true;
                return;
            }
            let Some(byte_offset) = word_index.checked_mul(8) else {
                self.failed = true;
                return;
            };
            let Some(word_bytes) = byte_offset
                .checked_add(8)
                .and_then(|end| self.bytes.get_mut(byte_offset..end))
            else {
                self.failed = true;
                return;
            };
            let Ok(old_word) = <[u8; 8]>::try_from(&*word_bytes) else {
                self.failed = true;
                return;
            };
            let mask = if count == 64 {
                u64::MAX
            } else {
                (1_u64 << count) - 1
            };
            let inserted = (value & mask) << bit_offset;
            word_bytes.copy_from_slice(&(u64::from_le_bytes(old_word) | inserted).to_le_bytes());
            let Some(next) = self.bit_len.checked_add(count) else {
                self.failed = true;
                return;
            };
            self.bit_len = next;
            remaining -= count;
            if count < 64 {
                value >>= count;
            }
        }
    }

    #[implements("FR-101-AC-21")]
    fn write_zeroes(&mut self, bits: usize) {
        let Some(next) = self.bit_len.checked_add(bits) else {
            self.failed = true;
            return;
        };
        if next > self.bit_capacity {
            self.failed = true;
            return;
        }
        self.bit_len = next;
    }
}

struct BitReader<'a> {
    bytes: &'a [u8],
    bit_len: usize,
    bit_index: usize,
}

fn read_zero_bits(reader: &mut BitReader<'_>, mut count: usize) -> Option<()> {
    while count > 0 {
        let width = u8::try_from(count.min(64)).ok()?;
        if reader.read(width)? != 0 {
            return None;
        }
        count -= usize::from(width);
    }
    Some(())
}

impl<'a> BitReader<'a> {
    #[implements("FR-101-AC-21")]
    fn new(bytes: &'a [u8], bit_len: usize) -> Option<Self> {
        let byte_len = packed_word_count(bit_len)?.checked_mul(8)?;
        (bytes.len() == byte_len).then_some(Self {
            bytes,
            bit_len,
            bit_index: 0,
        })
    }

    #[implements("FR-101-AC-21")]
    fn read_bit(&mut self) -> Option<bool> {
        self.read(1).map(|bit| bit != 0)
    }

    #[implements("FR-101-AC-21")]
    fn read(&mut self, bits: u8) -> Option<u64> {
        let end = self.bit_index.checked_add(usize::from(bits))?;
        if end > self.bit_len {
            return None;
        }
        let mut result = 0_u64;
        let mut result_offset = 0_usize;
        let mut remaining = usize::from(bits);
        while remaining > 0 {
            let word_index = self.bit_index / 64;
            let bit_offset = self.bit_index % 64;
            let count = remaining.min(64 - bit_offset);
            let byte_offset = word_index.checked_mul(8)?;
            let word_bytes = self.bytes.get(byte_offset..byte_offset.checked_add(8)?)?;
            let word = u64::from_le_bytes(word_bytes.try_into().ok()?);
            let mask = if count == 64 {
                u64::MAX
            } else {
                (1_u64 << count) - 1
            };
            let fragment = (word >> bit_offset) & mask;
            result |= fragment.checked_shl(u32::try_from(result_offset).ok()?)?;
            self.bit_index = self.bit_index.checked_add(count)?;
            result_offset = result_offset.checked_add(count)?;
            remaining -= count;
        }
        Some(result)
    }

    #[implements("FR-101-AC-21")]
    fn skip(&mut self, bits: usize) -> Option<()> {
        let next = self.bit_index.checked_add(bits)?;
        (next <= self.bit_len).then(|| self.bit_index = next)
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::runtime_contract::RowLayoutErrorCode;
    use super::super::native_ir::NativeFiniteCode;
    use super::super::RowUpdate;
    use super::*;
    use filament_exact::FloatType;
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

        let owner = layout.view().expect("native layout projects");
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

    fn object_reference() -> ObjectReference {
        object_reference_to("object-type")
    }

    fn object_reference_to(type_name: &str) -> ObjectReference {
        object_reference_named(type_name, "member")
    }

    fn object_reference_named(type_name: &str, object_name: &str) -> ObjectReference {
        roomy(|bounds, storage| {
            let target = EffectiveId::construct(
                None,
                filament_exact::OriginalDeclarationKey::construct(
                    "packed-test".to_owned(),
                    type_name.to_owned(),
                    bounds,
                    storage,
                )
                .expect("checked declaration identity"),
                bounds,
                storage,
            )
            .expect("checked effective identity");
            ObjectReference::construct(
                crate::test_ids::universe_id("packed-test"),
                target,
                filament_exact::ObjectId::construct(object_name.to_owned(), bounds, storage)
                    .expect("valid object id"),
                bounds,
                storage,
            )
            .expect("checked object reference")
        })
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

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_field_lookup_and_updates_preserve_omitted_parent_fields() {
        let reference = object_reference();
        let target = reference.object_type().clone();
        let layout = layout_with_references(
            ValueType::Boolean,
            &BTreeMap::from([(target, vec![reference.clone()])]),
        );
        layout
            .field_id(
                &declaration("population"),
                &reference,
                &declaration("field"),
            )
            .expect("checked field resolves");
        let parent_state = state_with_value(Value::Boolean(false));
        let parent = pack(&layout, &parent_state).expect("parent packs");
        let parent_bytes = parent
            .with_row_bytes(<[u8]>::to_vec)
            .expect("parent row remains retained");
        let expected =
            pack(&layout, &state_with_value(Value::Boolean(true))).expect("updated state packs");
        let mut output = RowBuffer::new();
        let updated = parent
            .with_row_view(|row| {
                roomy(|bounds, storage| {
                    layout.apply_updates(
                        row,
                        &[RowUpdate::Field {
                            population: &declaration("population"),
                            object: &reference,
                            field: &declaration("field"),
                            value: &FieldValue::Present(Value::Boolean(true)),
                        }],
                        &mut output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained");
        updated.expect("one field update applies");
        let expected_bytes = expected
            .with_row_bytes(<[u8]>::to_vec)
            .expect("expected row remains retained");
        assert_eq!(output.as_slice(), expected_bytes);
        assert_eq!(
            parent
                .with_row_bytes(<[u8]>::to_vec)
                .expect("parent row remains retained"),
            parent_bytes,
            "the borrowed parent remains unchanged"
        );
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_duplicate_update_refuses_and_clears_output() {
        let reference = object_reference();
        let target = reference.object_type().clone();
        let layout = layout_with_references(
            ValueType::Boolean,
            &BTreeMap::from([(target, vec![reference.clone()])]),
        );
        layout
            .field_id(
                &declaration("population"),
                &reference,
                &declaration("field"),
            )
            .expect("checked field resolves");
        let parent = pack(&layout, &state_with_value(Value::Boolean(false))).expect("parent packs");
        let mut output = RowBuffer::new();
        output
            .try_extend_from_slice(&[0xff])
            .expect("initial output grows");
        let error = parent
            .with_row_view(|row| {
                roomy(|bounds, storage| {
                    layout.apply_updates(
                        row,
                        &[
                            RowUpdate::Field {
                                population: &declaration("population"),
                                object: &reference,
                                field: &declaration("field"),
                                value: &FieldValue::Present(Value::Boolean(true)),
                            },
                            RowUpdate::Field {
                                population: &declaration("population"),
                                object: &reference,
                                field: &declaration("field"),
                                value: &FieldValue::Present(Value::Boolean(false)),
                            },
                        ],
                        &mut output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect_err("duplicate target is rejected");
        assert_eq!(error.code, RowLayoutErrorCode::DuplicateTarget);
        assert!(
            output.as_slice().is_empty(),
            "refusal clears pending output"
        );
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_lookup_rejects_reference_with_ambiguous_population_owner() {
        let reference = object_reference();
        let target = reference.object_type().clone();
        let population = |name: &str| StatePopulation {
            key: declaration(name),
            member_types: vec![declaration("object-type")],
            symmetric: false,
        };
        let fields = BTreeMap::from([(
            declaration("object-type"),
            Arc::new(vec![StateField {
                key: declaration("field"),
                name: "value".to_owned(),
                value_type: admitted(ValueType::Boolean),
                optional: false,
            }]),
        )]);
        let populations = [
            population("first-population"),
            population("second-population"),
        ];
        let layout = roomy(|bounds, storage| {
            PackedLayout::new(
                &populations,
                &BTreeMap::from([
                    (declaration("first-population"), vec!["member".to_owned()]),
                    (declaration("second-population"), vec!["member".to_owned()]),
                ]),
                &fields,
                &BTreeMap::from([(target, vec![reference.clone()])]),
                true,
                bounds,
                storage,
            )
            .expect("roomy bounds")
        })
        .expect("bounded scalar type has a packed layout");

        let error = layout
            .field_id(
                &declaration("first-population"),
                &reference,
                &declaration("field"),
            )
            .expect_err("ambiguous reference owner is not admitted to either population");
        assert_eq!(error.code, RowLayoutErrorCode::UnknownTarget);
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_field_and_remove_updates_bind_reference_to_active_variant() {
        let reference_a = object_reference_to("type-a");
        let reference_b = object_reference_to("type-b");
        let target_a = reference_a.object_type().clone();
        let target_b = reference_b.object_type().clone();
        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("type-a"), declaration("type-b")],
            symmetric: false,
        };
        let fields = BTreeMap::from([
            (
                declaration("type-a"),
                Arc::new(vec![StateField {
                    key: declaration("field-a"),
                    name: "a".to_owned(),
                    value_type: admitted(ValueType::Boolean),
                    optional: false,
                }]),
            ),
            (
                declaration("type-b"),
                Arc::new(vec![
                    StateField {
                        key: declaration("field-a"),
                        name: "a".to_owned(),
                        value_type: admitted(ValueType::Boolean),
                        optional: false,
                    },
                    StateField {
                        key: declaration("field-b"),
                        name: "b".to_owned(),
                        value_type: admitted(ValueType::Boolean),
                        optional: false,
                    },
                ]),
            ),
        ]);
        let layout = roomy(|bounds, storage| {
            PackedLayout::new(
                &[population],
                &BTreeMap::from([(declaration("population"), vec!["member".to_owned()])]),
                &fields,
                &BTreeMap::from([
                    (target_a, vec![reference_a.clone()]),
                    (target_b, vec![reference_b.clone()]),
                ]),
                true,
                bounds,
                storage,
            )
            .expect("two-variant layout is admitted")
        })
        .expect("two-variant layout is admitted");
        assert_eq!(
            layout
                .field_id(
                    &declaration("population"),
                    &reference_a,
                    &declaration("field-b"),
                )
                .expect_err("A reference cannot select B's field")
                .code,
            RowLayoutErrorCode::UnknownField
        );
        layout
            .field_id(
                &declaration("population"),
                &reference_b,
                &declaration("field-a"),
            )
            .expect("shared field identity resolves through either declared variant");
        let parent_state = ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("type-a"),
                        fields: BTreeMap::from([(
                            declaration("field-a"),
                            admitted(Value::Boolean(false)),
                        )]),
                    }),
                )])),
            )]),
            extents: Vec::new(),
        };
        let parent = pack(&layout, &parent_state).expect("A parent packs");
        let mut output = RowBuffer::new();
        let remove_error = parent
            .with_row_view(|row| {
                roomy(|bounds, storage| {
                    layout.apply_updates(
                        row,
                        &[RowUpdate::Remove {
                            population: &declaration("population"),
                            object: &reference_b,
                        }],
                        &mut output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect_err("B cannot remove active A");
        assert_eq!(remove_error.code, RowLayoutErrorCode::UnknownTarget);

        let field_error = parent
            .with_row_view(|row| {
                roomy(|bounds, storage| {
                    layout.apply_updates(
                        row,
                        &[RowUpdate::Field {
                            population: &declaration("population"),
                            object: &reference_b,
                            field: &declaration("field-b"),
                            value: &FieldValue::Present(Value::Boolean(true)),
                        }],
                        &mut output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect_err("B field cannot update active A");
        assert_eq!(field_error.code, RowLayoutErrorCode::UnknownField);
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_membership_update_requires_and_applies_active_fields() {
        let reference = object_reference();
        let target = reference.object_type().clone();
        let layout = layout_with_references(
            ValueType::Boolean,
            &BTreeMap::from([(target, vec![reference.clone()])]),
        );
        layout
            .field_id(
                &declaration("population"),
                &reference,
                &declaration("field"),
            )
            .expect("checked field resolves");
        let parent_state = ModelState {
            populations: BTreeMap::from([(declaration("population"), Arc::new(BTreeMap::new()))]),
            extents: Vec::new(),
        };
        let parent = pack(&layout, &parent_state).expect("empty population packs");
        let mut output = RowBuffer::new();
        let updated = parent
            .with_row_view(|row| {
                roomy(|bounds, storage| {
                    layout.apply_updates(
                        row,
                        &[
                            RowUpdate::Create {
                                population: &declaration("population"),
                                object: &reference,
                            },
                            RowUpdate::Field {
                                population: &declaration("population"),
                                object: &reference,
                                field: &declaration("field"),
                                value: &FieldValue::Present(Value::Boolean(true)),
                            },
                        ],
                        &mut output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained");
        updated.expect("membership plus complete field update applies");
        let expected = pack(&layout, &state_with_value(Value::Boolean(true)))
            .expect("expected populated state packs");
        let expected_bytes = expected
            .with_row_bytes(<[u8]>::to_vec)
            .expect("expected row remains retained");
        assert_eq!(output.as_slice(), expected_bytes);

        let mut reverse_output = RowBuffer::new();
        parent
            .with_row_view(|row| {
                roomy(|bounds, storage| {
                    layout.apply_updates(
                        row,
                        &[
                            RowUpdate::Field {
                                population: &declaration("population"),
                                object: &reference,
                                field: &declaration("field"),
                                value: &FieldValue::Present(Value::Boolean(true)),
                            },
                            RowUpdate::Create {
                                population: &declaration("population"),
                                object: &reference,
                            },
                        ],
                        &mut reverse_output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect("field may precede its simultaneous creation");
        assert_eq!(reverse_output.as_slice(), expected_bytes);

        let created_row = RowRef::try_from_bytes(reverse_output.as_slice(), layout.row_schema())
            .expect("created row validates");
        let mut removed_output = RowBuffer::new();
        roomy(|bounds, storage| {
            layout.apply_updates(
                created_row,
                &[RowUpdate::Remove {
                    population: &declaration("population"),
                    object: &reference,
                }],
                &mut removed_output,
                bounds,
            )
        })
        .expect("existing object removes");
        let empty = ModelState {
            populations: BTreeMap::from([(declaration("population"), Arc::new(BTreeMap::new()))]),
            extents: Vec::new(),
        };
        let expected_empty = pack(&layout, &empty).expect("empty state packs");
        assert_eq!(
            removed_output.as_slice(),
            expected_empty
                .with_row_bytes(<[u8]>::to_vec)
                .expect("empty expected row remains retained")
        );

        let mut refused = RowBuffer::new();
        let error = parent
            .with_row_view(|row| {
                roomy(|bounds, storage| {
                    layout.apply_updates(
                        row,
                        &[RowUpdate::Create {
                            population: &declaration("population"),
                            object: &reference,
                        }],
                        &mut refused,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect_err("active nonoptional field cannot be left uninitialized");
        assert_eq!(error.code, RowLayoutErrorCode::InvalidPath);
        assert!(
            refused.as_slice().is_empty(),
            "refusal clears pending output"
        );
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_option_null_differs_from_absent_and_wrong_domain_empty_option_refuses() {
        let payload_type = integer_type(0, 3);
        let option_type = roomy(|bounds, storage| {
            ValueType::option(integer_type(0, 3), bounds, storage).expect("option type admits")
        });
        let reference = object_reference();
        let references =
            BTreeMap::from([(reference.object_type().clone(), vec![reference.clone()])]);
        let option_layout = two_field_layout_with_references(option_type, true, &references);
        let parent_state = ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("object-type"),
                        fields: BTreeMap::from([(
                            declaration("second"),
                            admitted(Value::Boolean(true)),
                        )]),
                    }),
                )])),
            )]),
            extents: Vec::new(),
        };
        let parent = pack(&option_layout, &parent_state).expect("omitted option packs");
        let mut updated_bytes = RowBuffer::new();
        parent
            .with_row_view(|row| {
                roomy(|bounds, storage| {
                    option_layout.apply_updates(
                        row,
                        &[RowUpdate::Field {
                            population: &declaration("population"),
                            object: &reference,
                            field: &declaration("first"),
                            value: &FieldValue::Null,
                        }],
                        &mut updated_bytes,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect("null Option update applies");
        let present_null = ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("object-type"),
                        fields: BTreeMap::from([
                            (
                                declaration("first"),
                                admitted(option_value(&payload_type, None)),
                            ),
                            (declaration("second"), admitted(Value::Boolean(true))),
                        ]),
                    }),
                )])),
            )]),
            extents: Vec::new(),
        };
        let expected = pack(&option_layout, &present_null).expect("present null Option packs");
        assert_eq!(
            updated_bytes.as_slice(),
            expected
                .with_row_bytes(<[u8]>::to_vec)
                .expect("expected row remains retained")
        );
        assert_ne!(
            updated_bytes.as_slice(),
            parent
                .with_row_bytes(<[u8]>::to_vec)
                .expect("parent row remains retained"),
            "explicit null differs from absent"
        );

        let option_state = state_with_value(option_value(&payload_type, None));
        let wrong_option_type = roomy(|bounds, storage| {
            ValueType::option(integer_type(0, 3), bounds, storage).expect("option type admits")
        });
        let wrong_option_layout = layout_with_references(wrong_option_type, &references);
        let option_parent = pack(&wrong_option_layout, &option_state).expect("Option packs");
        let empty_option_parent = pack(
            &wrong_option_layout,
            &ModelState {
                populations: BTreeMap::from([(
                    declaration("population"),
                    Arc::new(BTreeMap::new()),
                )]),
                extents: Vec::new(),
            },
        )
        .expect("empty Option state packs");
        let mut created_null = RowBuffer::new();
        empty_option_parent
            .with_row_view(|row| {
                roomy(|bounds, storage| {
                    wrong_option_layout.apply_updates(
                        row,
                        &[
                            RowUpdate::Create {
                                population: &declaration("population"),
                                object: &reference,
                            },
                            RowUpdate::Field {
                                population: &declaration("population"),
                                object: &reference,
                                field: &declaration("field"),
                                value: &FieldValue::Null,
                            },
                        ],
                        &mut created_null,
                        bounds,
                    )
                })
            })
            .expect("empty parent row remains retained")
            .expect("Null initializes required Option field");
        assert_eq!(
            created_null.as_slice(),
            option_parent
                .with_row_bytes(<[u8]>::to_vec)
                .expect("expected Option row remains retained")
        );
        let wrong_option = option_value(&ValueType::Boolean, None);
        let mut refused = RowBuffer::new();
        let error = option_parent
            .with_row_view(|row| {
                roomy(|bounds, storage| {
                    wrong_option_layout.apply_updates(
                        row,
                        &[RowUpdate::Field {
                            population: &declaration("population"),
                            object: &reference,
                            field: &declaration("field"),
                            value: &FieldValue::Present(wrong_option),
                        }],
                        &mut refused,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect_err("wrong empty Option payload domain refuses");
        assert_eq!(error.code, RowLayoutErrorCode::UnsupportedDomain);

        let non_option_layout = layout_with_references(ValueType::Boolean, &references);
        let non_option_parent = pack(&non_option_layout, &state_with_value(Value::Boolean(false)))
            .expect("boolean parent packs");
        let error = non_option_parent
            .with_row_view(|row| {
                roomy(|bounds, storage| {
                    non_option_layout.apply_updates(
                        row,
                        &[RowUpdate::Field {
                            population: &declaration("population"),
                            object: &reference,
                            field: &declaration("field"),
                            value: &FieldValue::Null,
                        }],
                        &mut refused,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect_err("non-Option null refuses");
        assert_eq!(error.code, RowLayoutErrorCode::UnsupportedDomain);
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_update_rejects_invalid_untouched_parent_bits() {
        let layout = layout(ValueType::Boolean);
        let mut invalid_bytes = vec![0; layout.row_schema().byte_len];
        invalid_bytes[0] = 0b10;
        let parent = RowRef::try_from_bytes(&invalid_bytes, layout.row_schema())
            .expect("outer padding remains canonical");
        let mut output = RowBuffer::new();
        let error = roomy(|bounds, storage| layout.apply_updates(parent, &[], &mut output, bounds))
            .expect_err("invalid untouched payload is rejected");
        assert_eq!(error.code, RowLayoutErrorCode::InvalidSchema);
        assert!(output.as_slice().is_empty(), "refusal clears output");

        let payload_type = integer_type(0, 3);
        let option_type = roomy(|bounds, storage| {
            ValueType::option(integer_type(0, 3), bounds, storage).expect("option type admits")
        });
        let reference = object_reference();
        let references = BTreeMap::from([(reference.object_type().clone(), vec![reference])]);
        let option_layout = layout_with_references(option_type, &references);
        let option_state = state_with_value(option_value(&payload_type, None));
        let option_parent = pack(&option_layout, &option_state).expect("Option packs");
        let mut invalid_nested = option_parent
            .with_row_bytes(<[u8]>::to_vec)
            .expect("Option row remains retained");
        invalid_nested[0] |= 1 << 2;
        let parent = RowRef::try_from_bytes(&invalid_nested, option_layout.row_schema())
            .expect("outer padding remains canonical");
        let error =
            roomy(|bounds, storage| option_layout.apply_updates(parent, &[], &mut output, bounds))
                .expect_err("unused nested Option payload bits are rejected");
        assert_eq!(error.code, RowLayoutErrorCode::InvalidSchema);
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_update_encodes_admitted_reverse_insertion_map_without_storage_budget() {
        roomy(|bounds, storage| {
            let entries = || {
                from_admitted_map(
                    MapType::new(
                        integer_type(0, 3),
                        ValueType::Boolean,
                        Some(filament_exact::CardinalityBound::new(0, 3).expect("bound")),
                    )
                    .expect("integer map key is a leaf"),
                    vec![
                        (Value::Integer(Integer::from(2_i64)), Value::Boolean(false)),
                        (Value::Integer(Integer::from(1_i64)), Value::Boolean(true)),
                    ],
                    bounds,
                    storage,
                )
                .expect("reverse insertion map is admitted and normalized")
            };
            let reference = object_reference();
            let references =
                BTreeMap::from([(reference.object_type().clone(), vec![reference.clone()])]);
            let layout_map_type = MapType::new(
                integer_type(0, 3),
                ValueType::Boolean,
                Some(filament_exact::CardinalityBound::new(0, 3).expect("bound")),
            )
            .expect("integer map key is a leaf");
            let layout =
                layout_with_references(ValueType::Map(admitted(layout_map_type)), &references);
            let empty_map = from_admitted_map(
                MapType::new(
                    integer_type(0, 3),
                    ValueType::Boolean,
                    Some(filament_exact::CardinalityBound::new(0, 3).expect("bound")),
                )
                .expect("empty map type is admitted"),
                Vec::new(),
                bounds,
                storage,
            )
            .expect("empty map is admitted");
            let parent = pack(&layout, &state_with_value(empty_map)).expect("empty row packs");
            let map_value = entries();
            let expected =
                pack(&layout, &state_with_value(entries())).expect("canonical map state packs");
            let mut output = RowBuffer::new();
            parent
                .with_row_view(|row| {
                    layout.apply_updates(
                        row,
                        &[RowUpdate::Field {
                            population: &declaration("population"),
                            object: &reference,
                            field: &declaration("field"),
                            value: &FieldValue::Present(map_value),
                        }],
                        &mut output,
                        bounds,
                    )
                })
                .expect("parent row remains retained")
                .expect("map update applies without a StorageBudget argument");
            assert_eq!(
                output.as_slice(),
                expected
                    .with_row_bytes(<[u8]>::to_vec)
                    .expect("expected row remains retained")
            );
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_create_leaves_omitted_optional_fields_absent() {
        let reference = object_reference();
        let references =
            BTreeMap::from([(reference.object_type().clone(), vec![reference.clone()])]);
        let layout = two_field_layout_with_references(ValueType::Boolean, true, &references);
        let empty = ModelState {
            populations: BTreeMap::from([(declaration("population"), Arc::new(BTreeMap::new()))]),
            extents: Vec::new(),
        };
        let parent = pack(&layout, &empty).expect("empty state packs");
        let mut output = RowBuffer::new();
        parent
            .with_row_view(|row| {
                roomy(|bounds, storage| {
                    layout.apply_updates(
                        row,
                        &[
                            RowUpdate::Create {
                                population: &declaration("population"),
                                object: &reference,
                            },
                            RowUpdate::Field {
                                population: &declaration("population"),
                                object: &reference,
                                field: &declaration("second"),
                                value: &FieldValue::Present(Value::Boolean(true)),
                            },
                        ],
                        &mut output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect("mandatory field initializes and optional stays absent");
        let expected = ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("object-type"),
                        fields: BTreeMap::from([(
                            declaration("second"),
                            admitted(Value::Boolean(true)),
                        )]),
                    }),
                )])),
            )]),
            extents: Vec::new(),
        };
        let expected = pack(&layout, &expected).expect("expected created row packs");
        assert_eq!(
            output.as_slice(),
            expected
                .with_row_bytes(<[u8]>::to_vec)
                .expect("expected row remains retained")
        );
    }

    fn field_value(state: &ModelState) -> &Value {
        &state.populations[&declaration("population")]["member"].fields[&declaration("field")]
    }

    fn assert_typed_round_trip(value_type: ValueType, value: Value) {
        let layout = layout(value_type);
        let original = state_with_value(value);
        let packed = pack(&layout, &original).expect("bounded value packs");
        let row = packed
            .with_row_bytes(<[u8]>::to_vec)
            .expect("packed row stays live");
        let tiles = packed
            .with_row_tiles(3, |tiles| tiles.map(<[u8]>::to_vec).collect::<Vec<_>>())
            .expect("packed row tiles stay live");
        assert_eq!(tiles.concat(), row, "tiles cover the row exactly");
        let restored = unpack(&layout, &packed).expect("bounded value restores");
        assert_eq!(
            pack(&layout, &restored),
            Some(packed),
            "restored value preserves its exact packed identity"
        );
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn packed_word_codec_is_little_endian_and_checks_fragments() {
        assert!(matches!(
            fallible_vec::<u64>(usize::MAX),
            Err(Stop::Physical(PhysicalStop::Allocation { .. }))
        ));
        let mut writer = BitWriter::with_capacity(69).expect("two-word row allocation");
        writer.write(0x0123_4567_89ab_cdef, 64);
        writer.write(0b1_0101, 5);
        assert!(!writer.failed);
        assert_eq!(writer.bit_len, 69);
        assert_eq!(
            writer.bytes.get(0..8),
            Some(&0x0123_4567_89ab_cdef_u64.to_le_bytes()[..])
        );
        assert_eq!(writer.bytes.get(8..16), Some(&0x15_u64.to_le_bytes()[..]));

        let mut reader = BitReader::new(&writer.bytes, 69).expect("word-sized row");
        assert_eq!(reader.read(64), Some(0x0123_4567_89ab_cdef));
        assert_eq!(reader.read(5), Some(0b1_0101));
        assert_eq!(reader.read(1), None);
        assert_eq!(reader.skip(usize::MAX), None);
        assert!(BitReader::new(&writer.bytes[..8], 69).is_none());

        let mut short_writer = BitWriter::with_capacity(3).expect("one-word row allocation");
        short_writer.write(0b1111, 4);
        assert!(short_writer.failed);
        assert_eq!(short_writer.bit_len, 0);
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn bounded_sequence_set_bag_and_map_round_trip() {
        roomy(|bounds, storage| {
            let range = || {
                ValueType::Int(
                    filament_exact::IntegerInterval::construct(
                        Integer::from(0_i64),
                        Integer::from(7_i64),
                        bounds,
                        storage,
                    )
                    .expect("nonempty integer range"),
                )
            };
            let bound = Some(filament_exact::CardinalityBound::new(0, 3).expect("valid bound"));
            for kind in [
                CollectionKind::Sequence,
                CollectionKind::Set,
                CollectionKind::Bag,
                CollectionKind::OrderedSet,
            ] {
                let collection_type = CollectionType::new(kind, range(), bound);
                let value = completed(form_collection(
                    &collection_type,
                    vec![
                        Value::Integer(Integer::from(3_i64)),
                        Value::Integer(Integer::from(1_i64)),
                    ],
                    bounds,
                    storage,
                ))
                .expect("valid bounded collection");
                let value_type = ValueType::Collection(admitted(
                    collection_type
                        .checked_copy(bounds, storage)
                        .expect("type descriptor copy"),
                ));
                assert_typed_round_trip(value_type, value);
            }

            let nested_collection = CollectionType::new(
                CollectionKind::Sequence,
                range(),
                Some(filament_exact::CardinalityBound::new(0, 2).expect("valid bound")),
            );
            let nested_payload_type = ValueType::Collection(admitted(
                nested_collection
                    .checked_copy(bounds, storage)
                    .expect("nested collection type copies"),
            ));
            let nested_collection_value = completed(form_collection(
                &nested_collection,
                vec![Value::Integer(Integer::from(2_i64))],
                bounds,
                storage,
            ))
            .expect("nested collection value is admitted");
            let nested_option = option_value(&nested_payload_type, Some(nested_collection_value));
            let nested_option_type = roomy(|bounds, storage| {
                ValueType::option(
                    nested_payload_type
                        .checked_copy(bounds, storage)
                        .expect("nested option payload copies"),
                    bounds,
                    storage,
                )
                .expect("nested option type is admitted")
            });
            assert_typed_round_trip(nested_option_type, nested_option);

            let map_type = MapType::new(range(), range(), bound).expect("leaf map key type");
            let map_value = from_admitted_map(
                map_type
                    .checked_copy(bounds, storage)
                    .expect("map type copy"),
                vec![
                    (
                        Value::Integer(Integer::from(2_i64)),
                        Value::Integer(Integer::from(5_i64)),
                    ),
                    (
                        Value::Integer(Integer::from(1_i64)),
                        Value::Integer(Integer::from(4_i64)),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("valid bounded map");
            let reversed_value = from_admitted_map(
                map_type
                    .checked_copy(bounds, storage)
                    .expect("map type copy"),
                vec![
                    (
                        Value::Integer(Integer::from(1_i64)),
                        Value::Integer(Integer::from(4_i64)),
                    ),
                    (
                        Value::Integer(Integer::from(2_i64)),
                        Value::Integer(Integer::from(5_i64)),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("same bounded map in reverse insertion order");
            let value_type = ValueType::Map(admitted(map_type));
            let map_layout = layout(value_type);
            let packed = pack(&map_layout, &state_with_value(map_value)).expect("map packs");
            let reversed_state = state_with_value(reversed_value);
            let reversed = pack(&map_layout, &reversed_state).expect("reversed map packs");
            assert_eq!(packed, reversed, "map rows use canonical key order");
            let restored = unpack(&map_layout, &packed).expect("map restores");
            assert_eq!(pack(&map_layout, &restored), Some(packed));

            let float_map_type = MapType::new(
                ValueType::Float(FloatType::exact(IeeeWidth::Binary64)),
                range(),
                bound,
            )
            .expect("bounded float-key map type");
            let float_map_entries = || {
                vec![
                    (
                        Value::Float(IeeeValue::binary64(0x8000_0000_0000_0000)),
                        Value::Integer(Integer::from(3_i64)),
                    ),
                    (
                        Value::Float(IeeeValue::binary64(0)),
                        Value::Integer(Integer::from(4_i64)),
                    ),
                ]
            };
            let float_map = from_admitted_map(
                float_map_type
                    .checked_copy(bounds, storage)
                    .expect("float map type copy"),
                float_map_entries(),
                bounds,
                storage,
            )
            .expect("valid bounded float-key map");
            let reversed_float_map = from_admitted_map(
                float_map_type
                    .checked_copy(bounds, storage)
                    .expect("float map type copy"),
                vec![
                    (
                        Value::Float(IeeeValue::binary64(0)),
                        Value::Integer(Integer::from(4_i64)),
                    ),
                    (
                        Value::Float(IeeeValue::binary64(0x8000_0000_0000_0000)),
                        Value::Integer(Integer::from(3_i64)),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("same bounded float-key map in reverse insertion order");
            let float_layout = layout(ValueType::Map(admitted(float_map_type)));
            let float_packed = pack(&float_layout, &state_with_value(float_map))
                .expect("float map keys pack in canonical total order");
            let reversed_float_packed = pack(&float_layout, &state_with_value(reversed_float_map))
                .expect("reversed float map keys pack");
            assert_eq!(float_packed, reversed_float_packed);
            let float_restored = unpack(&float_layout, &float_packed).expect("float map restores");
            assert_eq!(pack(&float_layout, &float_restored), Some(float_packed));

            let row_bytes = map_layout
                .schema
                .bit_len
                .saturating_add(63)
                .checked_div(64)
                .unwrap_or(usize::MAX)
                .saturating_mul(8);
            let row_lease = ModelRowArena::one_row_storage_bytes(row_bytes);
            let order_lease = 2 * std::mem::size_of::<usize>();
            let bounded = StorageBudget::new(
                filament_exact::StorageClass::Workspace,
                u64::try_from(row_lease + order_lease - 1).expect("fixture size fits"),
            );
            assert!(map_layout
                .pack(&reversed_state, bounds, &bounded)
                .expect("optional map sort refusal does not stop execution")
                .is_none());
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_updates_reject_noncanonical_set_and_map_order() {
        roomy(|bounds, storage| {
            let range = || {
                ValueType::Int(
                    filament_exact::IntegerInterval::construct(
                        Integer::from(0_i64),
                        Integer::from(7_i64),
                        bounds,
                        storage,
                    )
                    .expect("nonempty integer range"),
                )
            };
            let maximum = Some(filament_exact::CardinalityBound::new(0, 3).expect("bound"));
            let set_type = CollectionType::new(CollectionKind::Set, range(), maximum);
            let set_value = completed(form_collection(
                &set_type,
                vec![
                    Value::Integer(Integer::from(2_i64)),
                    Value::Integer(Integer::from(1_i64)),
                ],
                bounds,
                storage,
            ))
            .expect("set is admitted");
            let set_layout = layout(ValueType::Collection(admitted(set_type)));
            let set_state = state_with_value(set_value);
            let set_row = pack(&set_layout, &set_state).expect("set row packs");
            let set_object = &set_layout.schema.populations[0].objects[0];
            let set_field_offset = 1 + usize::from(set_object.type_bits);
            let mut reversed_set = set_row
                .with_row_bytes(<[u8]>::to_vec)
                .expect("row retained");
            let elements = set_field_offset + 2;
            set_row_bits(&mut reversed_set, elements, 3, 2).expect("first key fits");
            set_row_bits(&mut reversed_set, elements + 3, 3, 1).expect("second key fits");
            let invalid_set = RowRef::try_from_bytes(&reversed_set, set_layout.row_schema())
                .expect("outer row shape is valid");
            let mut output = RowBuffer::new();
            assert_eq!(
                set_layout
                    .apply_updates(invalid_set, &[], &mut output, bounds)
                    .expect_err("reordered set entries are noncanonical")
                    .code,
                RowLayoutErrorCode::InvalidSchema
            );
            assert!(output.as_slice().is_empty());
            let mut duplicate_set = reversed_set.clone();
            set_row_bits(&mut duplicate_set, elements, 3, 1).expect("first key fits");
            set_row_bits(&mut duplicate_set, elements + 3, 3, 1).expect("second key fits");
            let invalid_set = RowRef::try_from_bytes(&duplicate_set, set_layout.row_schema())
                .expect("outer row shape is valid");
            assert_eq!(
                set_layout
                    .apply_updates(invalid_set, &[], &mut output, bounds)
                    .expect_err("duplicate set members are noncanonical")
                    .code,
                RowLayoutErrorCode::InvalidSchema
            );

            let map_type = MapType::new(range(), range(), maximum).expect("map key type");
            let map_value = from_admitted_map(
                map_type
                    .checked_copy(bounds, storage)
                    .expect("map type copy"),
                vec![
                    (
                        Value::Integer(Integer::from(2_i64)),
                        Value::Integer(Integer::from(4_i64)),
                    ),
                    (
                        Value::Integer(Integer::from(1_i64)),
                        Value::Integer(Integer::from(3_i64)),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("map is admitted");
            let map_layout = layout(ValueType::Map(admitted(map_type)));
            let map_row = pack(&map_layout, &state_with_value(map_value)).expect("map packs");
            let map_object = &map_layout.schema.populations[0].objects[0];
            let map_field_offset = 1 + usize::from(map_object.type_bits);
            let mut reversed_map = map_row
                .with_row_bytes(<[u8]>::to_vec)
                .expect("row retained");
            let entries = map_field_offset + 2;
            set_row_bits(&mut reversed_map, entries, 3, 2).expect("first key fits");
            set_row_bits(&mut reversed_map, entries + 6, 3, 1).expect("second key fits");
            let invalid_map = RowRef::try_from_bytes(&reversed_map, map_layout.row_schema())
                .expect("outer row shape is valid");
            assert_eq!(
                map_layout
                    .apply_updates(invalid_map, &[], &mut output, bounds)
                    .expect_err("reordered map keys are noncanonical")
                    .code,
                RowLayoutErrorCode::InvalidSchema
            );
            assert!(output.as_slice().is_empty());
            let mut duplicate_map = reversed_map.clone();
            set_row_bits(&mut duplicate_map, entries, 3, 1).expect("first key fits");
            set_row_bits(&mut duplicate_map, entries + 6, 3, 1).expect("second key fits");
            let invalid_map = RowRef::try_from_bytes(&duplicate_map, map_layout.row_schema())
                .expect("outer row shape is valid");
            assert_eq!(
                map_layout
                    .apply_updates(invalid_map, &[], &mut output, bounds)
                    .expect_err("duplicate map keys are noncanonical")
                    .code,
                RowLayoutErrorCode::InvalidSchema
            );
            assert!(output.as_slice().is_empty());
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_key_validation_uses_exact_float_and_reference_order() {
        let negative_zero = 0x8000_0000_0000_0000_u64.to_le_bytes();
        let positive_zero = 0_u64.to_le_bytes();
        let mut negative = BitReader {
            bytes: &negative_zero,
            bit_len: 64,
            bit_index: 0,
        };
        let mut positive = BitReader {
            bytes: &positive_zero,
            bit_len: 64,
            bit_index: 0,
        };

        let low = object_reference_named("object-type", "a");
        let high = object_reference_named("object-type", "z");
        let reference_code = PackedValueType::Reference {
            target: low.object_type().clone(),
            references: vec![high, low],
            bits: 1,
        };
        let high_rank = 0_u64.to_le_bytes();
        let low_rank = 1_u64.to_le_bytes();
        let mut high_reader = BitReader {
            bytes: &high_rank,
            bit_len: 1,
            bit_index: 0,
        };
        let mut low_reader = BitReader {
            bytes: &low_rank,
            bit_len: 1,
            bit_index: 0,
        };
        roomy(|bounds, _storage| {
            assert_eq!(
                PackedValueType::Binary64
                    .compare_bits(&mut negative, &mut positive, bounds)
                    .expect("float comparison is bounded"),
                Some(Ordering::Less)
            );
            assert_eq!(
                reference_code
                    .compare_bits(&mut high_reader, &mut low_reader, bounds)
                    .expect("reference comparison is bounded"),
                Some(Ordering::Greater)
            );
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_set_of_maps_survives_empty_update_validation() {
        roomy(|bounds, storage| {
            let map_bound = Some(filament_exact::CardinalityBound::new(0, 2).expect("map bound"));
            let optional_boolean = ValueType::option(ValueType::Boolean, bounds, storage)
                .expect("optional Boolean type is admitted");
            let map_type = MapType::new(
                ValueType::Boolean,
                optional_boolean
                    .checked_copy(bounds, storage)
                    .expect("map value type copy"),
                map_bound,
            )
            .expect("Boolean map type is admitted");
            let first_map = from_admitted_map(
                map_type
                    .checked_copy(bounds, storage)
                    .expect("first map type copy"),
                vec![
                    (
                        Value::Boolean(false),
                        option_value(&ValueType::Boolean, None),
                    ),
                    (
                        Value::Boolean(true),
                        option_value(&ValueType::Boolean, Some(Value::Boolean(false))),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("first map is admitted");
            let second_map = from_admitted_map(
                map_type
                    .checked_copy(bounds, storage)
                    .expect("second map type copy"),
                vec![
                    (
                        Value::Boolean(false),
                        option_value(&ValueType::Boolean, None),
                    ),
                    (
                        Value::Boolean(true),
                        option_value(&ValueType::Boolean, Some(Value::Boolean(true))),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("second map is admitted");
            let set_type = CollectionType::new(
                CollectionKind::Set,
                ValueType::Map(admitted(
                    map_type
                        .checked_copy(bounds, storage)
                        .expect("nested map type copy"),
                )),
                Some(filament_exact::CardinalityBound::new(0, 2).expect("set bound")),
            );
            let set = completed(form_collection(
                &set_type,
                vec![first_map, second_map],
                bounds,
                storage,
            ))
            .expect("set of maps is admitted");
            let layout = layout(ValueType::Collection(admitted(
                set_type
                    .checked_copy(bounds, storage)
                    .expect("set type copy"),
            )));
            let row = pack(&layout, &state_with_value(set)).expect("set-of-maps row packs");
            let expected = row
                .with_row_bytes(<[u8]>::to_vec)
                .expect("row remains retained");
            let mut output = RowBuffer::new();
            row.with_row_view(|parent| {
                layout
                    .apply_updates(parent, &[], &mut output, bounds)
                    .expect("nested map keys validate under Exact ordering")
            })
            .expect("row remains retained");
            assert_eq!(output.as_slice(), expected);
        });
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
        two_field_layout_with_references(first_type, first_optional, &BTreeMap::new())
    }

    fn two_field_layout_with_references(
        first_type: ValueType,
        first_optional: bool,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
    ) -> PackedLayout {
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
                references,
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
        assert!(layout.estimated_descriptor_bytes() >= std::mem::size_of::<PackedSchema>());
        assert_eq!(layout.packed_row_bytes(), 8, "rows pad to one u64 word");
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

        let bounded = self::layout(integer_type(0, 2));
        roomy(|bounds, storage| {
            let mut writer = BitWriter::with_capacity(bounded.schema.bit_len)
                .expect("malformed rank row has the right word capacity");
            writer.write_bit(true);
            writer.write(3, 2);
            writer.write_zeroes(bounded.schema.bit_len - writer.bit_len);
            let id = bounded
                .rows
                .intern_owned(writer.bytes)
                .expect("the malformed fixture row is stored");
            let malformed = PackedModelState {
                _rows: bounded.rows.clone(),
                id,
                schema: SharedArc::clone(&bounded.schema),
            };
            assert!(bounded
                .unpack(&malformed, bounds, storage)
                .expect("malformed rank declines packed restoration")
                .is_none());
        });
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn equivalent_layout_owners_compare_rows_by_exact_schema_and_bytes() {
        let left = layout(integer_type(0, 7));
        let right = layout(integer_type(0, 7));
        let left_row = pack(&left, &state(3)).expect("left layout packs");
        let right_row = pack(&right, &state(3)).expect("right layout packs");
        assert_eq!(
            left_row, right_row,
            "equivalent layouts compare across owners"
        );

        let unequal = layout(integer_type(10, 17));
        let unequal_row = pack(&unequal, &state(13)).expect("same rank packs");
        assert_ne!(
            left_row, unequal_row,
            "schema identity distinguishes equal bits"
        );
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn insufficient_optional_row_storage_declines_packing() {
        let layout = layout(ValueType::Boolean);
        let (bounds, _) = crate::test_support::context();
        let storage = StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
        assert!(layout
            .pack(&state_with_value(Value::Boolean(true)), &bounds, &storage)
            .expect("packing refusal is optional")
            .is_none());
        assert!(layout
            .pack_strict(&state_with_value(Value::Boolean(true)), &bounds, &storage)
            .is_err());
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn snapshot_restore_preserves_origin_and_key_memo_custody() {
        let layout = SharedArc::new(layout(ValueType::Boolean));
        let anchor = fsl_semantics::model::observation::SelectedAnchor {
            kind: fsl_semantics::model::observation::AnchorKind::Initialization,
            name: "packed-snapshot".to_owned(),
        };
        let mut original = ModelSimState::anchored_admitted(
            state_with_value(Value::Boolean(false)),
            anchor,
            fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        );
        original
            .write_field(
                &declaration("population"),
                "member",
                &declaration("field"),
                Some(admitted(Value::Boolean(true))),
            )
            .expect("native write records origin shadowing");
        let (original_indices, Some(original_writes)) = original
            .origin_custody()
            .expect("admitted origin indices stay attached")
        else {
            panic!("native write mask is recorded");
        };

        let (bounds, storage) = crate::test_support::context();
        let snapshot =
            PackedModelSnapshot::pack(SharedArc::clone(&layout), &original, &bounds, &storage)
                .expect("snapshot pack succeeds")
                .expect("state fits the checked layout");
        let restored = snapshot
            .unpack(&bounds, &storage)
            .expect("snapshot restore succeeds")
            .expect("packed state is valid");
        let (restored_indices, Some(restored_writes)) = restored
            .origin_custody()
            .expect("restored origin indices stay attached")
        else {
            panic!("restored write mask is retained");
        };
        assert!(original_indices.shares_storage_with(restored_indices));
        assert!(std::sync::Arc::ptr_eq(original_writes, restored_writes));
        assert!(original.shares_key_memo(&restored));
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn canonical_fallback_restore_preserves_origin_and_key_memo_custody() {
        let anchor = fsl_semantics::model::observation::SelectedAnchor {
            kind: fsl_semantics::model::observation::AnchorKind::Initialization,
            name: "canonical-snapshot".to_owned(),
        };
        let mut original = ModelSimState::anchored_admitted(
            state_with_value(Value::Boolean(false)),
            anchor,
            fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        );
        original
            .write_field(
                &declaration("population"),
                "member",
                &declaration("field"),
                Some(admitted(Value::Boolean(true))),
            )
            .expect("native write records origin shadowing");
        let (indices, Some(writes)) = original.origin_custody().expect("origin indices") else {
            panic!("write mask");
        };
        let snapshot = CanonicalModelSnapshot::new(
            vec![1, 2, 3],
            original.provenance().clone(),
            original.packed_metadata(),
        );
        let decoded = ModelSimState::new(
            original.state().clone(),
            ModelStateProvenance::RestoredFromKey { effect: None },
        );
        let restored = snapshot.restore(decoded);
        let (restored_indices, Some(restored_writes)) =
            restored.origin_custody().expect("restored origin indices")
        else {
            panic!("restored write mask");
        };
        assert!(indices.shares_storage_with(restored_indices));
        assert!(std::sync::Arc::ptr_eq(writes, restored_writes));
        assert!(original.shares_key_memo(&restored));
        assert_eq!(restored.provenance(), original.provenance());
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn packed_rows_compare_across_equivalent_owners_but_not_unequal_layouts() {
        let first_layout = layout(ValueType::Boolean);
        let equivalent_layout = layout(ValueType::Boolean);
        let first =
            pack(&first_layout, &state_with_value(Value::Boolean(true))).expect("boolean packs");
        let equivalent = pack(&equivalent_layout, &state_with_value(Value::Boolean(true)))
            .expect("same checked state packs under another owner");
        assert_eq!(
            first, equivalent,
            "layout identity is structural across owners"
        );

        let integer_layout = layout(integer_type(0, 1));
        let same_bits = pack(&integer_layout, &state(1)).expect("integer packs");
        assert_ne!(
            first, same_bits,
            "equal bits under unequal schemas are not equal states"
        );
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

    fn assert_optional_row(packed: &PackedModelState) {
        packed
            .with_row_bytes(|row| assert_eq!(row, &[0x09, 0, 0, 0, 0, 0, 0, 0]))
            .expect("packed row is live");
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn absent_optional_field_reserves_its_payload_before_following_fields() {
        let layout = two_field_layout(ValueType::Boolean, true);
        let packed = pack(&layout, &two_field_state(None, true)).expect("state packs");

        // Object-present bit, absent tag, zeroed Boolean payload, then true.
        assert_optional_row(&packed);
        assert_eq!(layout.view().expect("native layout projects").bit_len, 4);
        assert_eq!(layout.view().expect("native layout projects").byte_len, 1);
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
        assert_optional_row(&packed);
        assert_eq!(
            layout.view().expect("native layout projects").objects[0].variants[0].fields[0]
                .bit_offset,
            1
        );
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
        let owner = layout.view().expect("native layout projects");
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
        assert_optional_row(&packed);
        packed
            .with_row_bytes(|row| native.validate_padded_row(row))
            .expect("packed row is live")
            .expect("owner row obeys the padded view");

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
            nested_layout
                .view()
                .expect("native layout projects")
                .objects[0]
                .variants[0]
                .fields[0]
                .bit_offset
        );
        assert_eq!(nested_field.bit_width, 2);
        assert!(!nested_field.optional);
        assert!(matches!(
            &nested_field.finite_code,
            NativeFiniteCode::OptionalNoneThenPayloadPlusOne { .. }
        ));
        assert_optional_row(&nested_packed);
        nested_packed
            .with_row_bytes(|row| nested_native.validate_padded_row(row))
            .expect("packed row is live")
            .expect("nested owner row obeys the padded view");
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn native_view_keeps_owner_object_order_and_offsets() {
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
        let owner = layout.view().expect("native layout projects");
        let checked = checked_native_layout(&layout);
        let native = layout
            .native_view(&checked)
            .expect("owner matches checked rows");

        // The layout uses the admitted universe order, even for unsorted keys.
        assert_eq!(
            owner
                .objects
                .iter()
                .map(|row| row.key.as_str())
                .collect::<Vec<_>>(),
            ["zeta", "alpha"]
        );
        assert_eq!(
            native
                .objects
                .iter()
                .map(|row| row.identity.key.as_slice())
                .collect::<Vec<_>>(),
            [b"zeta".as_slice(), b"alpha".as_slice()]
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

        let owner = layout.view().expect("native layout projects");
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
