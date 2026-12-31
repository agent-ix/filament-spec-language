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

use super::super::INVALID_PACKED_FIELD as INVALID;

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
                project_state_population(sink, population, names, |sink| {
                    for object in layout
                        .objects
                        .iter()
                        .filter(|row| &row.identity.population == population)
                    {
                        sink.visit()?;
                        if read_packed_bits(bytes, object.presence_bit, 1).ok_or(INVALID)? == 0 {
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
                        let key = std::str::from_utf8(&object.identity.key).map_err(|_| INVALID)?;
                        project_state_object(
                            sink,
                            &system.model,
                            population,
                            &variant.declaration,
                            key,
                            names,
                            |sink| project_record(sink, variant, bytes, typing, ctx),
                        )?;
                    }
                    Ok(())
                })?;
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
    project_state_record(sink, &variant.declaration, |sink| {
        for (field, slot) in fields.iter().zip(&variant.fields) {
            sink.visit()?;
            if field.key != slot.declaration || field.optional != slot.optional {
                return Err(INVALID);
            }
            project_state_field(sink, &field.name, |sink| {
                project_field(sink, slot, bytes, typing, ctx)
            })?;
        }
        Ok(())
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
            let (tag, payload) = option_parts(bits)?;
            return match tag {
                OptionTag::Null => sink.scalar(Scalar::Null),
                OptionTag::None => tagged(sink, "option", |sink| {
                    sink.name("value")?;
                    sink.scalar(Scalar::Null)
                }),
                OptionTag::Some => tagged(sink, "option", |sink| {
                    sink.name("value")?;
                    project_code(sink, inner, payload, typing, ctx)
                }),
            };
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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum OptionTag {
    Null,
    None,
    Some,
}

fn option_parts(bits: u128) -> Result<(OptionTag, u128), ModelKeyError> {
    let payload = bits >> 2;
    let tag = match bits & 0b11 {
        0 if payload == 0 => OptionTag::Null,
        1 if payload == 0 => OptionTag::None,
        2 => OptionTag::Some,
        _ => return Err(INVALID),
    };
    Ok((tag, payload))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-120-AC-4", "FR-1097-AC-9")]
    #[test]
    fn packed_option_projection_matches_authored_values() {
        let (bounds, _) = crate::test_support::context();
        let ctx = EvalContext::route_root(
            &bounds,
            filament_eval::StorageLimits::default(),
            crate::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let domain = NativeValueDomain::Optional {
            inner: Box::new(NativeValueDomain::Boolean),
            depth: 1,
        };
        for (bits, payload) in [(1, None), (2, Some(false)), (6, Some(true))] {
            let value = crate::test_support::option(
                filament_exact::ValueType::Boolean,
                payload.map(Value::Boolean),
            );
            let packed = retained(|sink| project_code(sink, &domain, bits, Typing::none(), &ctx));
            let authored =
                retained(|sink| project_value(sink, &value, Typing::none(), None, false));
            assert_eq!(packed, authored);
        }
    }

    #[test]
    fn packed_option_projection_distinguishes_null_none_and_some_tags() {
        assert_eq!(option_parts(0), Ok((OptionTag::Null, 0)));
        assert_eq!(option_parts(1), Ok((OptionTag::None, 0)));
        assert_eq!(option_parts(2), Ok((OptionTag::Some, 0)));
        assert_eq!(option_parts(3), Err(super::INVALID));
        assert_eq!(option_parts(6), Ok((OptionTag::Some, 1)));
        assert_eq!(option_parts(4), Err(super::INVALID), "Null has no payload");
        assert_eq!(option_parts(5), Err(super::INVALID), "None has no payload");
    }
}
