// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101 typed packed model-state representation.

use std::collections::BTreeMap;
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::{EffectiveId, EnumMember, Integer, ObjectReference, Value, ValueType};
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

/// A packed model state. Its bytes are private to the model checker.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedModelState(Vec<u8>);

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
    pub(crate) fn pack(layout: Arc<PackedLayout>, state: &ModelSimState) -> Option<Self> {
        Some(Self {
            state: layout.pack(state.state())?,
            layout,
            provenance: state.provenance().clone(),
        })
    }

    pub(crate) fn unpack(&self) -> Option<ModelSimState> {
        Some(ModelSimState::from_packed_parts(
            self.layout.unpack(&self.state)?,
            self.provenance.clone(),
        ))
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
    Integer {
        lower: Integer,
        upper: Integer,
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
        payload: Box<PackedValueType>,
        payload_type: ValueType,
    },
}

impl PackedLayout {
    /// Derive the fixed layout from checked population and field declarations.
    #[implements("FR-101-AC-21")]
    pub(crate) fn new(
        populations: &[StatePopulation],
        universes: &BTreeMap<DeclarationKey, Vec<String>>,
        fields: &BTreeMap<DeclarationKey, Vec<StateField>>,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
    ) -> Option<Self> {
        let mut packed_populations = Vec::with_capacity(populations.len());
        let mut bit_len = 0usize;
        for population in populations {
            let object_keys = universes.get(&population.key)?;
            let mut objects = Vec::with_capacity(object_keys.len());
            for object_key in object_keys {
                let mut variants = Vec::with_capacity(population.member_types.len());
                for type_identity in &population.member_types {
                    let declared = fields.get(type_identity)?;
                    let packed_fields = declared
                        .iter()
                        .map(|field| {
                            Some(PackedField {
                                key: field.key.clone(),
                                optional: field.optional,
                                value: PackedValueType::new(&field.value_type, references, 0)?,
                            })
                        })
                        .collect::<Option<Vec<_>>>()?;
                    let variant_bits = packed_fields
                        .iter()
                        .try_fold(0usize, |bits, field| bits.checked_add(field.bit_len()?))?;
                    variants.push(PackedObjectType {
                        identity: type_identity.clone(),
                        fields: packed_fields,
                        bit_len: variant_bits,
                    });
                }
                if variants.is_empty() {
                    return None;
                }
                let type_bits = bits_for_count(variants.len())?;
                let payload_bits = variants.iter().map(|variant| variant.bit_len).max()?;
                let object_bits = 1usize
                    .checked_add(usize::from(type_bits))?
                    .checked_add(payload_bits)?;
                bit_len = bit_len.checked_add(object_bits)?;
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
        Some(Self {
            populations: packed_populations,
            bit_len,
        })
    }

    /// Pack a state in this layout, or return `None` when it lies outside it.
    #[implements("FR-101-AC-21")]
    pub fn pack(&self, state: &ModelState) -> Option<PackedModelState> {
        if !state.extents.is_empty() || state.populations.len() != self.populations.len() {
            return None;
        }
        let mut writer = BitWriter::default();
        for population in &self.populations {
            let members = state.populations.get(&population.key)?;
            for object in &population.objects {
                let Some(value) = members.get(object.key.as_str()) else {
                    writer.write_bit(false);
                    writer.write_zeroes(usize::from(object.type_bits) + object.payload_bits);
                    continue;
                };
                writer.write_bit(true);
                let variant = object
                    .variants
                    .iter()
                    .position(|variant| variant.identity == value.type_identity)?;
                writer.write(variant as u64, object.type_bits);
                let variant = &object.variants[variant];
                if value.fields.len() > variant.fields.len() {
                    return None;
                }
                if value
                    .fields
                    .keys()
                    .any(|key| !variant.fields.iter().any(|field| field.key == *key))
                {
                    return None;
                }
                let start = writer.bit_len;
                for field in &variant.fields {
                    match value.fields.get(&field.key) {
                        Some(value) => {
                            if field.optional {
                                writer.write_bit(true);
                            }
                            field.value.pack(value, &mut writer)?;
                        }
                        None if field.optional => writer.write_bit(false),
                        None => return None,
                    }
                }
                writer.write_zeroes(object.payload_bits.checked_sub(writer.bit_len - start)?);
            }
            if members
                .keys()
                .any(|key| {
                    !population
                        .objects
                        .iter()
                        .any(|object| object.key.as_str() == key.as_ref())
                })
            {
                return None;
            }
        }
        if state.populations.keys().any(|key| {
            !self
                .populations
                .iter()
                .any(|population| population.key == *key)
        }) || writer.bit_len != self.bit_len
        {
            return None;
        }
        Some(PackedModelState(writer.bytes))
    }

    /// Reconstruct the typed state represented by `packed`.
    #[implements("FR-101-AC-21")]
    pub fn unpack(&self, packed: &PackedModelState) -> Option<ModelState> {
        let mut reader = BitReader::new(&packed.0, self.bit_len);
        let mut populations = BTreeMap::new();
        for population in &self.populations {
            let mut members = BTreeMap::new();
            for object in &population.objects {
                if !reader.read_bit()? {
                    reader.skip(usize::from(object.type_bits) + object.payload_bits)?;
                    continue;
                }
                let type_index = usize::try_from(reader.read(object.type_bits)?).ok()?;
                let variant = object.variants.get(type_index)?;
                let start = reader.bit_index;
                let mut fields = BTreeMap::new();
                for field in &variant.fields {
                    let present = !field.optional || reader.read_bit()?;
                    if present {
                        fields.insert(field.key.clone(), field.value.unpack(&mut reader)?);
                    }
                }
                reader.skip(object.payload_bits.checked_sub(reader.bit_index - start)?)?;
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
        (reader.bit_index == self.bit_len).then_some(ModelState {
            populations,
            extents: Vec::new(),
        })
    }
}

impl PackedValueType {
    fn new(
        value_type: &ValueType,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
        depth: usize,
    ) -> Option<Self> {
        if depth > 16 {
            return None;
        }
        match value_type {
            ValueType::Boolean => Some(Self::Boolean),
            ValueType::Int(interval) => {
                let distance = interval.upper().sub(interval.lower()).to_u64()?;
                let cardinality = distance.checked_add(1)?;
                Some(Self::Integer {
                    lower: interval.lower().clone(),
                    upper: interval.upper().clone(),
                    bits: bits_for_u64(cardinality)?,
                })
            }
            ValueType::Enum(shape) => {
                let variants: Vec<_> = shape.variants().cloned().collect();
                Some(Self::Enum {
                    bits: bits_for_count(variants.len())?,
                    variants,
                })
            }
            ValueType::Reference(target) => {
                let references = references.get(target)?.clone();
                Some(Self::Reference {
                    bits: bits_for_count(references.len())?,
                    references,
                })
            }
            ValueType::Option(payload) => Some(Self::Option {
                payload: Box::new(Self::new(payload, references, depth + 1)?),
                payload_type: payload.as_ref().clone(),
            }),
            _ => None,
        }
    }

    fn bit_len(&self) -> Option<usize> {
        Some(match self {
            Self::Boolean => 1,
            Self::Integer { bits, .. } | Self::Enum { bits, .. } | Self::Reference { bits, .. } => {
                usize::from(*bits)
            }
            Self::Option { payload, .. } => 1usize.checked_add(payload.bit_len()?)?,
        })
    }

    fn pack(&self, value: &Value, writer: &mut BitWriter) -> Option<()> {
        match (self, value) {
            (Self::Boolean, Value::Boolean(value)) => writer.write_bit(*value),
            (Self::Integer { lower, upper, bits }, Value::Integer(value)) => {
                if value < lower || value > upper {
                    return None;
                }
                let offset = value.sub(lower).to_u64()?;
                writer.write(offset, *bits);
            }
            (Self::Enum { variants, bits, .. }, Value::Enum(value)) => {
                let rank = variants
                    .iter()
                    .position(|variant| *variant == *value.variant())?;
                if u32::try_from(rank).ok()? != value.rank() {
                    return None;
                }
                writer.write(rank as u64, *bits);
            }
            (Self::Reference { references, bits }, Value::Reference(value)) => {
                let rank = references.iter().position(|reference| reference == value)?;
                writer.write(rank as u64, *bits);
            }
            (Self::Option { payload, .. }, Value::Option(value)) => match value.payload() {
                Some(value) => {
                    writer.write_bit(true);
                    payload.pack(value, writer)?;
                }
                None => writer.write_bit(false),
            },
            _ => return None,
        }
        Some(())
    }

    fn unpack(&self, reader: &mut BitReader<'_>) -> Option<Value> {
        Some(match self {
            Self::Boolean => Value::Boolean(reader.read_bit()?),
            Self::Integer { lower, bits, .. } => {
                let offset = Integer::from(reader.read(*bits)?);
                Value::Integer(lower.add(&offset))
            }
            Self::Enum { variants, bits, .. } => {
                let rank = usize::try_from(reader.read(*bits)?).ok()?;
                let variant = variants.get(rank)?.clone();
                Value::Enum(EnumMember::new(variant, u32::try_from(rank).ok()?))
            }
            Self::Reference { references, bits } => {
                let rank = usize::try_from(reader.read(*bits)?).ok()?;
                Value::Reference(references.get(rank)?.clone())
            }
            Self::Option {
                payload,
                payload_type,
            } => {
                if reader.read_bit()? {
                    filament_exact::OptionValue::from_admitted(
                        payload_type.clone(),
                        Some(payload.unpack(reader)?),
                    )
                } else {
                    filament_exact::OptionValue::from_admitted(payload_type.clone(), None)
                }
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
    use super::*;
    use ix_trace_rs::trace;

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
                        fields: BTreeMap::from([(declaration("field"), value)]),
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
            vec![StateField {
                key: declaration("field"),
                name: "value".to_owned(),
                value_type,
                optional: false,
            }],
        )]);
        PackedLayout::new(
            &[population],
            &BTreeMap::from([(declaration("population"), vec!["member".to_owned()])]),
            &fields,
            references,
        )
        .expect("bounded scalar types have a packed layout")
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn bounded_integer_layout_round_trips_and_is_injective() {
        let layout = layout(ValueType::Int(
            filament_exact::IntegerInterval::new(Integer::from(-100_i64), Integer::from(100_i64))
                .expect("nonempty integer range"),
        ));
        let states: Vec<_> = (-100..=100).map(state).collect();
        let packed: Vec<_> = states
            .iter()
            .map(|state| layout.pack(state).expect("inside declared range"))
            .collect();
        for (expected, packed_state) in states.iter().zip(&packed) {
            let unpacked = layout.unpack(packed_state).expect("unpack");
            assert_eq!(layout.pack(&unpacked), Some(packed_state.clone()));
            let Value::Integer(unpacked_value) = &unpacked.populations[&declaration("population")]
                ["member"]
                .fields[&declaration("field")]
            else {
                panic!("unpacked value keeps its integer type");
            };
            let Value::Integer(expected_value) = &expected.populations[&declaration("population")]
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
        assert!(layout.pack(&state(101)).is_none());
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn unbounded_integer_type_has_no_packed_layout() {
        assert!(PackedValueType::new(&ValueType::Integer, &BTreeMap::new(), 0).is_none());
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn boolean_enum_option_and_bounded_reference_values_round_trip() {
        let boolean_layout = layout(ValueType::Boolean);
        let boolean_state = state_with_value(Value::Boolean(true));
        let boolean = boolean_layout.pack(&boolean_state).expect("boolean packs");
        let boolean_unpacked = boolean_layout.unpack(&boolean).expect("boolean unpacks");
        assert!(matches!(
            field_value(&boolean_unpacked),
            Value::Boolean(true)
        ));

        let red = crate::test_ids::variant_id("packed-red");
        let blue = crate::test_ids::variant_id("packed-blue");
        let enum_type = ValueType::Enum(filament_exact::EnumShape::new(
            true,
            [red.clone(), blue.clone()],
        ));
        let enum_layout = layout(enum_type);
        for (variant, rank) in [(red, 0), (blue, 1)] {
            let enum_state = state_with_value(Value::Enum(EnumMember::new(variant, rank)));
            let packed = enum_layout.pack(&enum_state).expect("enum packs");
            let enum_unpacked = enum_layout.unpack(&packed).expect("enum unpacks");
            let Value::Enum(actual) = field_value(&enum_unpacked) else {
                panic!("unpacked enum keeps its type");
            };
            let Value::Enum(expected) = field_value(&enum_state) else {
                panic!("source enum keeps its type");
            };
            assert_eq!(actual.variant(), expected.variant());
            assert_eq!(actual.rank(), expected.rank());
        }

        let bounded_integer = ValueType::Int(
            filament_exact::IntegerInterval::new(Integer::from(0_i64), Integer::from(3_i64))
                .expect("nonempty range"),
        );
        let option_type = ValueType::Option(std::sync::Arc::new(bounded_integer.clone()));
        let option_layout = layout(option_type.clone());
        for payload in [None, Some(Value::Integer(Integer::from(2_i64)))] {
            let option_state = state_with_value(filament_exact::OptionValue::from_admitted(
                option_type.clone(),
                payload,
            ));
            let packed = option_layout.pack(&option_state).expect("option packs");
            let option_unpacked = option_layout.unpack(&packed).expect("option unpacks");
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
        let reference = ObjectReference::new(
            crate::test_ids::universe_id("packed-universe"),
            target.clone(),
            filament_exact::ObjectId::new("member").expect("valid object id"),
        );
        let reference_type = ValueType::Reference(target.clone());
        let reference_layout = layout_with_references(
            reference_type,
            &BTreeMap::from([(target, vec![reference.clone()])]),
        );
        let reference_state = state_with_value(Value::Reference(reference.clone()));
        let packed = reference_layout
            .pack(&reference_state)
            .expect("bounded reference packs");
        let reference_unpacked = reference_layout.unpack(&packed).expect("reference unpacks");
        let Value::Reference(actual) = field_value(&reference_unpacked) else {
            panic!("unpacked reference keeps its type");
        };
        assert_eq!(actual, &reference);
    }
}
