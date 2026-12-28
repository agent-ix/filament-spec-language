// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101 typed packed model-state representation.

use std::collections::BTreeMap;
use std::sync::Arc;

use crate::context::EvalContext;
use filament_checked::key::DeclarationKey;
use filament_exact::{
    evaluate_integer_arithmetic, Bounds, EffectiveId, EnumMember, IeeeValue, IeeeWidth, Integer,
    IntegerArithmetic, NativeIntegerInterval, ObjectReference, OptionValue, Outcome, Stop,
    StorageBox, StorageBudget, Value, ValueType,
};
use fsl_semantics::model::state::{ModelState, StateField, StateObject, StatePopulation};
use ix_trace_rs::implements;

use super::{ExpansionFailure, ModelSimState, ModelStateProvenance};

/// One immutable layout for the finite scalar state fields of a checked model.
///
/// Populations whose key universe is not finite, types with values this layout
/// cannot encode, and states containing relationship extents use canonical
/// key bytes as their fallback representation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedLayout {
    populations: Vec<PackedPopulation>,
    references: Vec<ObjectReference>,
    bit_len: usize,
}

/// A packed model state. Its bytes are private to the model checker.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedModelState(Vec<u8>);

impl PackedModelState {
    /// Wrap bytes returned by the native candidate kernel. Validation still
    /// occurs when the owning layout unpacks them.
    pub(crate) fn from_native_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }

    /// Borrow the exact injective packed-state bytes for the native EN-1
    /// transition compiler. The owning `PackedLayout` still validates every
    /// generated candidate before it is materialized as a model state.
    #[must_use]
    pub fn native_bytes(&self) -> &[u8] {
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
pub(super) struct PackedPopulation {
    pub(super) key: DeclarationKey,
    pub(super) objects: Vec<PackedObject>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PackedObject {
    pub(super) key: String,
    variants: Vec<PackedObjectType>,
    type_bits: u8,
    payload_bits: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PackedObjectType {
    pub(super) identity: DeclarationKey,
    pub(super) fields: Vec<PackedField>,
    bit_len: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PackedField {
    key: DeclarationKey,
    pub(super) name: String,
    optional: bool,
    value: PackedValueType,
}

impl PackedField {
    fn bit_len(&self) -> Option<usize> {
        self.value
            .bit_len()?
            .checked_add(usize::from(self.optional))
    }

    /// The outer option indicates a malformed row. The inner option is field
    /// presence and is separate from a present field whose value is `None`.
    pub(super) fn read_projected(
        &self,
        reader: &mut BitReader<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Option<Value>>, Stop> {
        if self.optional {
            match reader.read_bit() {
                Some(true) => {}
                Some(false) => {
                    return Ok(self
                        .value
                        .bit_len()
                        .and_then(|bits| reader.skip(bits))
                        .map(|()| None))
                }
                None => return Ok(None),
            }
        }
        self.value
            .unpack(reader, bounds, storage)
            .map(|value| value.map(Some))
    }
}

impl PackedObject {
    /// Return a reader restricted to this active variant's payload. Advance
    /// the parent reader by the entire slot, including inactive padding.
    pub(super) fn project<'a, 'b>(
        &'a self,
        reader: &mut BitReader<'b>,
    ) -> Option<Option<(&'a PackedObjectType, BitReader<'b>)>> {
        if !reader.read_bit()? {
            reader.skip(usize::from(self.type_bits) + self.payload_bits)?;
            return Some(None);
        }
        let tag = usize::try_from(reader.read(self.type_bits)?).ok()?;
        let variant = self.variants.get(tag)?;
        let end = reader.bit_index.checked_add(variant.bit_len)?;
        let payload = BitReader {
            bytes: reader.bytes,
            bit_len: end,
            bit_index: reader.bit_index,
        };
        reader.skip(self.payload_bits)?;
        (end <= reader.bit_index).then_some(Some((variant, payload)))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum PackedValueType {
    Boolean,
    Binary64,
    Integer {
        lower: StorageBox<Integer>,
        upper: StorageBox<Integer>,
        native_lower: Option<i128>,
        span: u64,
        bits: u8,
    },
    Enum {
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
    pub(super) fn project<'a, 'b>(
        &'a self,
        bytes: &'b [u8],
    ) -> Option<(&'a [PackedPopulation], BitReader<'b>)> {
        (bytes.len() == self.bit_len.div_ceil(8)).then(|| {
            (
                self.populations.as_slice(),
                BitReader::new(bytes, self.bit_len),
            )
        })
    }

    /// Export the exact packed bit layout as an immutable native-kernel
    /// descriptor. The fixed object identities live beside runtime presence
    /// and variant bits; neither is inferred from the other.
    #[implements("FR-1070-AC-1", "FR-1070-AC-5")]
    pub(crate) fn native_ir_layout<E>(
        &self,
        meter: &mut impl FnMut() -> Result<(), E>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<super::native_ir::NativeStateLayout>, super::native_ir::NativeIrExportError<E>>
    {
        use super::native_ir::{
            NativeFieldLayout, NativeIrExportError, NativeObjectIdentity, NativeObjectLayout,
            NativeReferenceIdentity, NativeStateLayout, NativeValueDomain, NativeVariantLayout,
        };

        fn domain<E>(
            value: &PackedValueType,
            meter: &mut impl FnMut() -> Result<(), E>,
            ctx: &EvalContext<'_>,
        ) -> Result<Option<NativeValueDomain>, NativeIrExportError<E>> {
            meter().map_err(NativeIrExportError::Meter)?;
            let domain = match value {
                PackedValueType::Boolean => NativeValueDomain::Boolean,
                PackedValueType::Binary64 => NativeValueDomain::Binary64,
                PackedValueType::Integer { lower, upper, .. } => NativeValueDomain::Integer {
                    lower: lower
                        .to_decimal_text(ctx.bounds(), ctx.builder())
                        .map_err(|stop| {
                            NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                        })?
                        .as_str()
                        .to_owned(),
                    lower_value: std::sync::Arc::new(
                        lower
                            .checked_copy(ctx.bounds(), ctx.builder())
                            .map_err(|stop| {
                                NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                            })?,
                    ),
                    upper: upper
                        .to_decimal_text(ctx.bounds(), ctx.builder())
                        .map_err(|stop| {
                            NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                        })?
                        .as_str()
                        .to_owned(),
                    upper_value: std::sync::Arc::new(
                        upper
                            .checked_copy(ctx.bounds(), ctx.builder())
                            .map_err(|stop| {
                                NativeIrExportError::Model(ExpansionFailure::from_stop(stop))
                            })?,
                    ),
                },
                PackedValueType::Enum {
                    variants, ordered, ..
                } => {
                    let Some(first) = variants.first() else {
                        return Ok(None);
                    };
                    let mut copied_variants = Vec::new();
                    for variant in variants {
                        meter().map_err(NativeIrExportError::Meter)?;
                        copied_variants.push(variant.clone());
                    }
                    NativeValueDomain::Enumeration {
                        declaration: first.owner().clone(),
                        variants: copied_variants,
                        ordered: *ordered,
                    }
                }
                PackedValueType::Reference {
                    target, references, ..
                } => {
                    let mut identities = Vec::new();
                    for reference in references {
                        meter().map_err(NativeIrExportError::Meter)?;
                        identities.push(NativeReferenceIdentity {
                            reference: reference.clone(),
                        });
                    }
                    NativeValueDomain::Reference {
                        target: target.clone(),
                        identities,
                    }
                }
                PackedValueType::Option { payload, .. } => {
                    let Some(inner) = domain(payload, meter, ctx)? else {
                        return Ok(None);
                    };
                    let depth = match &inner {
                        NativeValueDomain::Optional { depth, .. } => {
                            let Some(depth) = depth.checked_add(1) else {
                                return Ok(None);
                            };
                            depth
                        }
                        _ => 1,
                    };
                    NativeValueDomain::Optional {
                        inner: Box::new(inner),
                        depth,
                    }
                }
            };
            Ok(Some(domain))
        }

        let mut offset = 0_usize;
        let mut objects = Vec::new();
        for population in &self.populations {
            for object in &population.objects {
                meter().map_err(NativeIrExportError::Meter)?;
                let presence_bit = offset;
                let Some(variant_bit) = presence_bit.checked_add(1) else {
                    return Err(NativeIrExportError::UnrepresentableLayout);
                };
                let Some(payload_start) = variant_bit.checked_add(usize::from(object.type_bits))
                else {
                    return Err(NativeIrExportError::UnrepresentableLayout);
                };
                let mut variants = Vec::new();
                for variant in &object.variants {
                    meter().map_err(NativeIrExportError::Meter)?;
                    let mut field_offset = payload_start;
                    let mut fields = Vec::new();
                    for field in &variant.fields {
                        meter().map_err(NativeIrExportError::Meter)?;
                        let Some(width) = field.bit_len() else {
                            return Err(NativeIrExportError::UnrepresentableLayout);
                        };
                        let Ok(bit_width) = u8::try_from(width) else {
                            return Err(NativeIrExportError::UnrepresentableLayout);
                        };
                        let Some(value_domain) = domain(&field.value, meter, ctx)? else {
                            return Ok(None);
                        };
                        fields.push(NativeFieldLayout {
                            index: u32::MAX,
                            owner: None,
                            declaration: field.key.clone(),
                            name: field.name.clone(),
                            domain: value_domain,
                            optional: field.optional,
                            bit_offset: field_offset,
                            bit_width,
                        });
                        let Some(next) = field_offset.checked_add(width) else {
                            return Err(NativeIrExportError::UnrepresentableLayout);
                        };
                        field_offset = next;
                    }
                    variants.push(NativeVariantLayout {
                        declaration: variant.identity.clone(),
                        effective: None,
                        conforms_to: Vec::new(),
                        fields,
                    });
                }
                objects.push(NativeObjectLayout {
                    identity: NativeObjectIdentity {
                        population: population.key.clone(),
                        key: object.key.as_bytes().to_vec(),
                        universe: None,
                    },
                    variants,
                    presence_bit,
                    variant_bit,
                    variant_width: object.type_bits,
                });
                let Some(next) = payload_start.checked_add(object.payload_bits) else {
                    return Err(NativeIrExportError::UnrepresentableLayout);
                };
                offset = next;
            }
        }
        let mut references = Vec::new();
        for reference in &self.references {
            meter().map_err(NativeIrExportError::Meter)?;
            references.push(NativeReferenceIdentity {
                reference: reference.clone(),
            });
        }
        Ok(Some(NativeStateLayout {
            objects,
            references,
            bit_len: self.bit_len,
        }))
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
        match Self::new_metered(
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
        let mut packed_populations = Vec::new();
        let mut bit_len = 0usize;
        for population in populations {
            meter().map_err(PackedLayoutBuildError::Meter)?;
            let Some(object_keys) = universes.get(&population.key) else {
                return Ok(None);
            };
            let mut objects = Vec::new();
            for object_key in object_keys {
                meter().map_err(PackedLayoutBuildError::Meter)?;
                let mut variants = Vec::new();
                for type_identity in &population.member_types {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    let Some(declared) = fields.get(type_identity) else {
                        return Ok(None);
                    };
                    let mut packed_fields = Vec::new();
                    let mut variant_bits = 0usize;
                    for field in declared.iter() {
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
                            name: field.name.clone(),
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
        let mut packed_references = Vec::new();
        for values in references.values() {
            for reference in values {
                meter().map_err(PackedLayoutBuildError::Meter)?;
                packed_references.push(reference.clone());
            }
        }
        Ok(Some(Self {
            populations: packed_populations,
            references: packed_references,
            bit_len,
        }))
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
                            let Some(payload_bits) = field.value.bit_len() else {
                                return Ok(None);
                            };
                            writer.write_zeroes(payload_bits);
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
                    } else {
                        let Some(payload_bits) = field.value.bit_len() else {
                            return Ok(None);
                        };
                        if reader.skip(payload_bits).is_none() {
                            return Ok(None);
                        }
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

pub(super) enum PackedLayoutBuildError<E> {
    Meter(E),
    Model(Stop),
}

/// The result of one kernel operation, with its stop as the error.
fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

impl PackedValueType {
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
                let distance = packed_integer_offset(
                    IntegerArithmetic::Subtract(interval.upper(), interval.lower()),
                    interval.upper(),
                    interval.lower(),
                    bounds,
                    storage,
                )
                .map_err(PackedLayoutBuildError::Model)?;
                let Some(span) = distance.to_u64() else {
                    return Ok(None);
                };
                let Some(bits) = span.checked_add(1).and_then(bits_for_u64) else {
                    return Ok(None);
                };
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
                    upper: StorageBox::admitted(
                        interval
                            .upper()
                            .checked_copy(bounds, storage)
                            .map_err(PackedLayoutBuildError::Model)?,
                        bounds,
                        storage,
                    )
                    .map_err(PackedLayoutBuildError::Model)?,
                    native_lower: NativeIntegerInterval::try_from(interval)
                        .ok()
                        .map(NativeIntegerInterval::lower),
                    span,
                    bits,
                })
            }
            ValueType::Enum(shape) => {
                let variants: Vec<_> = shape.variants().cloned().collect();
                bits_for_count(variants.len()).map(|bits| Self::Enum {
                    bits,
                    variants,
                    ordered: shape.is_ordered(),
                })
            }
            ValueType::Reference(target) => references.get(target).and_then(|references| {
                bits_for_count(references.len()).map(|bits| Self::Reference {
                    bits,
                    target: target.clone(),
                    references: references.clone(),
                })
            }),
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
            (
                Self::Integer {
                    lower, upper, bits, ..
                },
                Value::Integer(value),
            ) => {
                if value < &**lower || value > &**upper {
                    return Ok(None);
                }
                let offset = packed_integer_offset(
                    IntegerArithmetic::Subtract(value, lower),
                    value,
                    lower,
                    bounds,
                    storage,
                )?;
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
                    let Some(payload_bits) = payload.bit_len() else {
                        return Ok(None);
                    };
                    writer.write_zeroes(payload_bits);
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
            Self::Integer {
                lower,
                native_lower,
                span,
                bits,
                ..
            } => {
                let Some(offset) = reader.read(*bits) else {
                    return Ok(None);
                };
                if offset > *span {
                    return Ok(None);
                }
                let integer = if let Some(lower) = native_lower {
                    Integer::from(lower + i128::from(offset))
                } else {
                    let offset = Integer::from(offset);
                    packed_integer_offset(
                        IntegerArithmetic::Add(lower, &offset),
                        lower,
                        &offset,
                        bounds,
                        storage,
                    )?
                };
                Some(Value::Integer(integer))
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
                    let Some(payload_bits) = payload.bit_len() else {
                        return Ok(None);
                    };
                    if reader.skip(payload_bits).is_none() {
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

/// Packing uses finite layout ordinals, whose magnitude is unrelated to the
/// semantic value limit (for example, 4 has ordinal 8 within [-4, 4]).
/// Arbitrary-precision codec scratch still uses the caller's live storage and
/// cancellation. The canonical writer admits the decoded integer itself.
fn packed_integer_offset(
    operation: IntegerArithmetic<'_>,
    left: &Integer,
    right: &Integer,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Integer, Stop> {
    let mut limits = *bounds.limits();
    limits.integer_bits = left
        .magnitude_bits()
        .max(right.magnitude_bits())
        .saturating_add(1);
    limits.value_occurrences = limits.value_occurrences.max(1);
    let scratch = Bounds::new(limits, bounds.cancel().clone());
    completed(evaluate_integer_arithmetic(
        operation, None, &scratch, storage,
    ))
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

pub(super) struct BitReader<'a> {
    bytes: &'a [u8],
    bit_len: usize,
    bit_index: usize,
}

impl<'a> BitReader<'a> {
    pub(super) fn exhausted(&self) -> bool {
        self.bit_index == self.bit_len
    }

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
    use super::*;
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
        state_with_named_values(vec![("field", value)])
    }

    fn state_with_named_values(values: Vec<(&str, Value)>) -> ModelState {
        ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("object-type"),
                        fields: values
                            .into_iter()
                            .map(|(name, value)| (declaration(name), admitted(value)))
                            .collect(),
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
        layout_with_fields(vec![("field", value_type, false)], references)
    }

    fn layout_with_fields(
        field_specs: Vec<(&str, ValueType, bool)>,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
    ) -> PackedLayout {
        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("object-type")],
            symmetric: false,
        };
        let fields = BTreeMap::from([(
            declaration("object-type"),
            std::sync::Arc::new(
                field_specs
                    .into_iter()
                    .map(|(name, value_type, optional)| StateField {
                        key: declaration(name),
                        name: name.to_owned(),
                        value_type: admitted(value_type),
                        optional,
                    })
                    .collect(),
            ),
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
    fn absent_optional_boolean_reserves_zero_bits_before_required_true() {
        let layout = layout_with_fields(
            vec![
                ("optional", ValueType::Boolean, true),
                ("required", ValueType::Boolean, false),
            ],
            &BTreeMap::new(),
        );
        let state = state_with_named_values(vec![("required", Value::Boolean(true))]);

        let packed = pack(&layout, &state).expect("optional field may be absent");
        assert_eq!(packed.0, [0b0000_1001]);

        let unpacked = unpack(&layout, &packed).expect("the reserved field payload is skipped");
        let object = &unpacked.populations[&declaration("population")]["member"];
        assert!(!object.fields.contains_key(&declaration("optional")));
        assert!(matches!(
            &*object.fields[&declaration("required")],
            Value::Boolean(true)
        ));
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn nested_none_reserves_zero_bits_before_following_field() {
        let nested_type = roomy(|bounds, storage| {
            let inner = ValueType::option(ValueType::Boolean, bounds, storage)
                .expect("roomy bounds for inner option");
            ValueType::option(inner, bounds, storage).expect("roomy bounds for outer option")
        });
        let inner_type = roomy(|bounds, storage| {
            ValueType::option(ValueType::Boolean, bounds, storage)
                .expect("roomy bounds for inner option value")
        });
        let layout = layout_with_fields(
            vec![
                ("nested", nested_type, false),
                ("tail", ValueType::Boolean, false),
            ],
            &BTreeMap::new(),
        );
        let inner_none = option_value(&ValueType::Boolean, None);
        let nested_some_none = option_value(&inner_type, Some(inner_none));
        let state = state_with_named_values(vec![
            ("nested", nested_some_none),
            ("tail", Value::Boolean(true)),
        ]);

        let packed = pack(&layout, &state).expect("nested options pack");
        assert_eq!(packed.0, [0b0001_0011]);

        let unpacked = unpack(&layout, &packed).expect("the nested reserved payload is skipped");
        let object = &unpacked.populations[&declaration("population")]["member"];
        assert!(matches!(
            &*object.fields[&declaration("tail")],
            Value::Boolean(true)
        ));
        let Value::Option(outer) = &*object.fields[&declaration("nested")] else {
            panic!("outer optional value remains present");
        };
        let Some(Value::Option(inner)) = outer.payload() else {
            panic!("outer option contains the nested option");
        };
        assert!(inner.payload().is_none());
    }
}
