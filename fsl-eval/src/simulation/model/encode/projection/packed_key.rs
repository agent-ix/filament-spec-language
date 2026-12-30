// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow a checked finite row directly into the ordinary JCS projection sink.

use super::*;
use crate::context::EvalContext;
use crate::simulation::model::{
    integer_arithmetic,
    native_expansion::read_packed_bits,
    native_ir::{NativeFieldLayout, NativeStateLayout, NativeValueDomain, NativeVariantLayout},
    ModelSystem,
};
use filament_exact::IntegerArithmetic;

const INVALID: ModelKeyError = ModelKeyError::Unsupported("invalid packed identity field");

#[implements("FR-120-AC-4", "FR-1097-AC-9")]
pub(in crate::simulation::model::encode) fn project_packed_state<
    S: ValueSink<Error = ModelKeyError>,
>(
    sink: &mut S,
    system: &ModelSystem<'_>,
    layout: &NativeStateLayout,
    bytes: &[u8],
    ctx: &EvalContext<'_>,
) -> Result<(), ModelKeyError> {
    let typing = system.typing();
    if !typing.clock_counts.is_empty()
        || !typing.clock_bits.is_empty()
        || !typing.clock_sizes.is_empty()
    {
        return Err(ModelKeyError::Unsupported("packed clock identity"));
    }
    let fresh = KeyNames::default();
    let names = typing.names.unwrap_or(&fresh);
    state_envelope(sink, |sink| {
        map(sink, ArrayOrder::MapKeys, |sink| {
            for declared in system.populations() {
                let population = &declared.key;
                sink.visit()?;
                entry(
                    sink,
                    |sink| sink.scalar(Scalar::PopulationName { population, names }),
                    |sink| {
                        map(sink, ArrayOrder::MapKeys, |sink| {
                            for object in layout
                                .objects
                                .iter()
                                .filter(|row| &row.identity.population == population)
                            {
                                sink.visit()?;
                                if read_packed_bits(bytes, object.presence_bit, 1).ok_or(INVALID)?
                                    == 0
                                {
                                    continue;
                                }
                                let index = read_packed_bits(
                                    bytes,
                                    object.variant_bit,
                                    usize::from(object.variant_width),
                                )
                                .and_then(|value| usize::try_from(value).ok())
                                .ok_or(INVALID)?;
                                let variant = object.variants.get(index).ok_or(INVALID)?;
                                let key = std::str::from_utf8(&object.identity.key)
                                    .map_err(|_| INVALID)?;
                                entry(
                                    sink,
                                    |sink| {
                                        sink.scalar(Scalar::ModelReference {
                                            model: &system.model,
                                            object_type: &variant.declaration,
                                            object: key,
                                            names,
                                        })
                                    },
                                    |sink| {
                                        sink.select_object(population, key);
                                        project_record(sink, variant, bytes, typing, ctx)
                                    },
                                )?;
                            }
                            Ok(())
                        })
                    },
                )?;
            }
            Ok(())
        })
    })
}

fn project_record<S: ValueSink<Error = ModelKeyError>>(
    sink: &mut S,
    variant: &NativeVariantLayout,
    bytes: &[u8],
    typing: Typing<'_>,
    ctx: &EvalContext<'_>,
) -> Result<(), ModelKeyError> {
    let fields = sink
        .cached_fields(typing.state_fields.ok_or(INVALID)?, &variant.declaration)?
        .ok_or(INVALID)?;
    if fields.len() != variant.fields.len() {
        return Err(INVALID);
    }
    tagged(sink, "record", |sink| {
        sink.name("name")?;
        sink.scalar(Scalar::DeclarationKey(&variant.declaration))?;
        sink.name("fields")?;
        sink.begin_array(ArrayOrder::Retained)?;
        for (field, slot) in fields.iter().zip(&variant.fields) {
            sink.visit()?;
            if field.key != slot.declaration || field.optional != slot.optional {
                return Err(INVALID);
            }
            sink.begin_object()?;
            sink.name("name")?;
            sink.text(&field.name)?;
            sink.name("value")?;
            project_field(sink, slot, bytes, typing, ctx)?;
            sink.end_object()?;
        }
        sink.end_array()
    })
}

fn project_field<S: ValueSink<Error = ModelKeyError>>(
    sink: &mut S,
    slot: &NativeFieldLayout,
    bytes: &[u8],
    typing: Typing<'_>,
    ctx: &EvalContext<'_>,
) -> Result<(), ModelKeyError> {
    let raw =
        read_packed_bits(bytes, slot.bit_offset, usize::from(slot.bit_width)).ok_or(INVALID)?;
    let mut bits = raw;
    if slot.optional {
        if bits == 0 {
            return sink.scalar(Scalar::Null);
        }
        if bits & 1 == 0 {
            return Err(INVALID);
        }
        bits >>= 1;
    }
    project_code(sink, &slot.domain, bits, typing, ctx)
}

fn project_code<S: ValueSink<Error = ModelKeyError>>(
    sink: &mut S,
    domain: &NativeValueDomain,
    bits: u128,
    typing: Typing<'_>,
    ctx: &EvalContext<'_>,
) -> Result<(), ModelKeyError> {
    use NativeValueDomain as Domain;
    let scalar = match domain {
        Domain::Optional { inner, .. } => {
            return tagged(sink, "option", |sink| {
                sink.name("value")?;
                match bits {
                    0 => sink.scalar(Scalar::Null),
                    n if n & 1 == 1 => project_code(sink, inner, n >> 1, typing, ctx),
                    _ => Err(INVALID),
                }
            })
        }
        Domain::Reference { identities, .. } => {
            let index = usize::try_from(bits).map_err(|_| INVALID)?;
            return sink.reference(&identities.get(index).ok_or(INVALID)?.reference);
        }
        Domain::Enumeration { variants, .. } => {
            let index = usize::try_from(bits).map_err(|_| INVALID)?;
            let member = variants.get(index).ok_or(INVALID)?;
            return project_enum(sink, typing, member);
        }
        Domain::Integer {
            lower_value,
            upper_value,
            ..
        } => {
            let offset = u64::try_from(bits).map_err(|_| INVALID)?;
            let value = integer_arithmetic(
                IntegerArithmetic::Add(lower_value, &Integer::from(offset)),
                ctx,
            )?;
            if &value > upper_value.as_ref() {
                return Err(INVALID);
            }
            Value::Integer(value)
        }
        Domain::Boolean if bits <= 1 => Value::Boolean(bits == 1),
        Domain::Binary64 => Value::Float(filament_exact::IeeeValue::binary64(
            u64::try_from(bits).map_err(|_| INVALID)?,
        )),
        _ => return Err(INVALID),
    };
    project_value(sink, &scalar, typing, None, false)
}
