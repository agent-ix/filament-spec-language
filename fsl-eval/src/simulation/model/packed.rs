// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101 typed packed model-state representation.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::{
    evaluate_integer_arithmetic, form_collection, from_admitted_map, Bounds, CollectionKind,
    CollectionType, EffectiveId, EnumMember, IeeeValue, IeeeWidth, Integer, IntegerArithmetic,
    MapType, ObjectReference, OptionValue, Outcome, PhysicalStop, Stop, StorageBox, StorageBudget,
    Value, ValueType,
};
use fsl_eval_kernel::model_rows::{ModelRowArena, ModelRowError, ModelRowId, RowTiles};
use fsl_semantics::model::state::{ModelState, StateField, StateObject, StatePopulation};
use ix_trace_rs::implements;
use triomphe::Arc as SharedArc;

use super::sim_state::PackedStateMetadata;
use super::{ModelSimState, ModelStateProvenance};

/// One immutable layout for the finite scalar state fields of a checked model.
///
/// Populations whose key universe is not finite, types with values this layout
/// cannot encode, and states containing relationship extents use canonical
/// key bytes as their fallback representation.
#[derive(Clone, Debug)]
pub struct PackedLayout {
    schema: SharedArc<PackedSchema>,
    rows: ModelRowArena,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PackedSchema {
    populations: Vec<PackedPopulation>,
    bit_len: usize,
}

impl PartialEq for PackedLayout {
    fn eq(&self, other: &Self) -> bool {
        self.schema == other.schema
    }
}

impl Eq for PackedLayout {}

/// A packed model state. Its bytes are private to the model checker.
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
        variants: Vec<filament_exact::VariantId>,
        bits: u8,
    },
    Reference {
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
        self.schema
            .bit_len
            .saturating_add(63)
            .checked_div(64)
            .unwrap_or(usize::MAX)
            .saturating_mul(8)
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
        let mut packed_populations = fallible_vec(populations.len())?;
        let mut bit_len = 0usize;
        for population in populations {
            let Some(object_keys) = universes.get(&population.key) else {
                return Ok(None);
            };
            let mut objects = fallible_vec(object_keys.len())?;
            for object_key in object_keys {
                let mut variants = fallible_vec(population.member_types.len())?;
                for type_identity in &population.member_types {
                    let Some(declared) = fields.get(type_identity) else {
                        return Ok(None);
                    };
                    let mut packed_fields = fallible_vec(declared.len())?;
                    let mut variant_bits = 0usize;
                    for field in declared.iter() {
                        let Some(value) = PackedValueType::new(
                            &field.value_type,
                            references,
                            binary64,
                            0,
                            bounds,
                            storage,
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
        let schema = SharedArc::try_new(PackedSchema {
            populations: packed_populations,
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
        Ok(Some(Self { schema, rows }))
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
        if !state.extents.is_empty() || state.populations.len() != self.schema.populations.len() {
            return Ok(None);
        }
        let byte_len = self
            .schema
            .bit_len
            .checked_add(63)
            .and_then(|bits| (bits / 64).checked_mul(8))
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
            Err(_) => match reserve_row(byte_len) {
                Ok(lease) => lease,
                Err(Stop::Cancelled { cause }) => return Err(Stop::Cancelled { cause }),
                Err(_) => return Ok(None),
            },
        };
        let Ok(mut writer) = BitWriter::with_capacity(self.schema.bit_len) else {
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
                                Err(_) => return Ok(None),
                            }
                        }
                        None if field.optional => writer.write_bit(false),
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
        let id = match self.rows.intern_owned_leased(writer.bytes, lease) {
            Ok(id) => id,
            Err(ModelRowError::Allocation) => return Ok(None),
            Err(
                ModelRowError::OffsetOverflow
                | ModelRowError::ReferenceOverflow
                | ModelRowError::WrongOwner
                | ModelRowError::UnknownRow
                | ModelRowError::EmptyTile
                | ModelRowError::InsufficientLease,
            ) => return Ok(None),
        };
        Ok(Some(PackedModelState {
            _rows: self.rows.clone(),
            id,
            schema: SharedArc::clone(&self.schema),
        }))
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

    fn unpack_bytes(
        &self,
        bytes: &[u8],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ModelState>, Stop> {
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

/// The result of one kernel operation, with its stop as the error.
fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

impl PackedValueType {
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

    #[implements("FR-101-AC-21")]
    fn new(
        value_type: &ValueType,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
        binary64: bool,
        depth: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        if depth > 16 {
            return Ok(None);
        }
        Ok(match value_type {
            ValueType::Boolean => Some(Self::Boolean),
            ValueType::Float(ty) if binary64 && ty.width() == IeeeWidth::Binary64 => {
                Some(Self::Binary64)
            }
            ValueType::Int(interval) => {
                let distance = completed(evaluate_integer_arithmetic(
                    IntegerArithmetic::Subtract(interval.upper(), interval.lower()),
                    None,
                    bounds,
                    storage,
                ))?;
                let Some(bits) = distance
                    .to_u64()
                    .and_then(|distance| distance.checked_add(1))
                    .and_then(bits_for_u64)
                else {
                    return Ok(None);
                };
                Some(Self::Integer {
                    lower: StorageBox::admitted(
                        interval.lower().checked_copy(bounds, storage)?,
                        bounds,
                        storage,
                    )?,
                    upper: StorageBox::admitted(
                        interval.upper().checked_copy(bounds, storage)?,
                        bounds,
                        storage,
                    )?,
                    bits,
                })
            }
            ValueType::Enum(shape) => {
                let mut variants = fallible_vec(shape.variants().count())?;
                variants.extend(shape.variants().cloned());
                bits_for_count(variants.len()).map(|bits| Self::Enum { bits, variants })
            }
            ValueType::Reference(target) => {
                if let Some(references) = references.get(target) {
                    let mut owned = fallible_vec(references.len())?;
                    owned.extend(references.iter().cloned());
                    bits_for_count(owned.len()).map(|bits| Self::Reference {
                        bits,
                        references: owned,
                    })
                } else {
                    None
                }
            }
            ValueType::Option(payload) => {
                let Some(inner) =
                    Self::new(payload, references, binary64, depth + 1, bounds, storage)?
                else {
                    return Ok(None);
                };
                Some(Self::Option {
                    payload: Self::try_shared(inner)?,
                    payload_type: StorageBox::admitted(
                        payload.checked_copy(bounds, storage)?,
                        bounds,
                        storage,
                    )?,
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
                let Some(element) = Self::new(
                    collection.element(),
                    references,
                    binary64,
                    depth + 1,
                    bounds,
                    storage,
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
                let Some(key) =
                    Self::new(map.key(), references, binary64, depth + 1, bounds, storage)?
                else {
                    return Ok(None);
                };
                let Some(value) = Self::new(
                    map.values(),
                    references,
                    binary64,
                    depth + 1,
                    bounds,
                    storage,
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
            (Self::Enum { variants, bits }, Value::Enum(value)) => {
                let Some(rank) = variants
                    .iter()
                    .position(|variant| *variant == *value.variant())
                    .filter(|rank| u32::try_from(*rank).ok() == Some(value.rank()))
                else {
                    return Ok(None);
                };
                writer.write(rank as u64, *bits);
            }
            (Self::Reference { references, bits }, Value::Reference(value)) => {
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
                None => writer.write_bit(false),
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
                    if element.pack(item, writer, bounds, storage)?.is_none() {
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
                let Some(order_bytes) = value
                    .entries()
                    .len()
                    .checked_mul(std::mem::size_of::<usize>())
                else {
                    return Ok(None);
                };
                let Ok(_order_lease) = storage.reserve(filament_exact::length_amount(order_bytes))
                else {
                    return Ok(None);
                };
                if ordered.try_reserve_exact(value.entries().len()).is_err() {
                    return Ok(None);
                }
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
                writer.write(count, *length_bits);
                for index in ordered {
                    bounds.poll()?;
                    let (entry_key, entry_value) = &value.entries()[index];
                    match key.pack(entry_key, writer, bounds, storage) {
                        Ok(Some(())) => {}
                        Ok(None) => return Ok(None),
                        Err(Stop::Cancelled { cause }) => {
                            return Err(Stop::Cancelled { cause });
                        }
                        Err(_) => return Ok(None),
                    }
                    match item_type.pack(entry_value, writer, bounds, storage) {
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
            Self::Enum { variants, bits } => {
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
            Self::Reference { references, bits } => reader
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

impl BitWriter {
    #[implements("FR-101-AC-21")]
    fn with_capacity(bit_capacity: usize) -> Result<Self, ()> {
        let byte_len = bit_capacity
            .checked_add(63)
            .and_then(|bits| (bits / 64).checked_mul(8))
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

impl<'a> BitReader<'a> {
    #[implements("FR-101-AC-21")]
    fn new(bytes: &'a [u8], bit_len: usize) -> Option<Self> {
        let byte_len = bit_len.checked_add(63)?.checked_div(64)?.checked_mul(8)?;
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
    use super::*;
    use filament_exact::FloatType;
    use ix_trace_rs::trace;

    /// Runs `run` under the fixture bounds and storage.
    fn roomy<R>(run: impl FnOnce(&Bounds, &StorageBudget) -> R) -> R {
        let (bounds, storage) = crate::test_support::context();
        run(&bounds, &storage)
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
}
