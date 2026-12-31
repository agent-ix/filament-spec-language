// SPDX-License-Identifier: AGPL-3.0-or-later
//! Materialization of one checked value for the ordinary expression evaluator.

use filament_exact::{FieldValue, Integer, Rational, Value, ValueType};
use fsl_eval_kernel::row_view::{RowField, RowRef, ValueChild, ValueRef, ValueSelector};

use super::super::super::runtime_contract::{RowLayout, RowLayoutError, RowLayoutErrorCode};
use super::{PackedCompositeShape, PackedLayout};
use crate::context::EvalContext;
use crate::value::stop::into_stop;

struct FieldRead<'a, 'b> {
    layout: &'a PackedLayout,
    row: RowRef<'a>,
    field: &'a RowField,
    ctx: &'a EvalContext<'b>,
}

fn malformed() -> RowLayoutError {
    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
}

impl PackedLayout {
    pub(super) fn materialize_payload(
        &self,
        row: RowRef<'_>,
        field: &RowField,
        ty: &ValueType,
        value: ValueRef<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<Value, RowLayoutError> {
        FieldRead {
            layout: self,
            row,
            field,
            ctx,
        }
        .value(ty, value, &mut Vec::new())
    }
}

impl FieldRead<'_, '_> {
    fn value(
        &self,
        ty: &ValueType,
        view: ValueRef<'_>,
        path: &mut Vec<ValueSelector>,
    ) -> Result<Value, RowLayoutError> {
        use filament_exact::{
            ClockPlaceReference, Decimal, EnumMember, IeeeValue, OptionValue, TextPayload,
            Timestamp,
        };
        let bounds = self.ctx.bounds();
        let storage = self.ctx.builder();
        bounds.poll().map_err(RowLayoutError::stopped)?;
        Ok(match (view, ty) {
            (ValueRef::Bool(value), _) => Value::Boolean(value),
            (ValueRef::Integer(bytes), _) => Value::Integer(self.integer(bytes)?),
            (ValueRef::Binary32Bits(bits), _) => Value::Float(IeeeValue::binary32(bits)),
            (ValueRef::Binary64Bits(bits), _) => Value::Float(IeeeValue::binary64(bits)),
            (
                ValueRef::Rational {
                    numerator,
                    denominator,
                },
                _,
            ) => Value::Rational(self.rational(numerator, denominator)?),
            (ValueRef::Decimal { coefficient, scale }, _) => Value::Decimal(
                Decimal::from_coefficient(self.integer(coefficient)?, scale, bounds)
                    .map_err(RowLayoutError::stopped)?,
            ),
            (
                ValueRef::Quantity {
                    numerator,
                    denominator,
                    unit_identity,
                },
                _,
            ) => Value::Quantity(filament_exact::Quantity::new(
                self.rational(numerator, denominator)?,
                unit_identity.clone(),
            )),
            (ValueRef::ClockReference { universe, text }, _) => Value::ClockReference(
                ClockPlaceReference::new(universe.clone(), text, bounds, storage)
                    .map_err(RowLayoutError::stopped)?,
            ),
            (ValueRef::String(value), _) => {
                Value::string(value, bounds, storage).map_err(RowLayoutError::stopped)?
            }
            (ValueRef::Text(value), ValueType::Text(text)) => {
                let payload = TextPayload::construct(value, None, bounds, storage)
                    .map_err(RowLayoutError::stopped)?;
                Value::Text(
                    into_stop(filament_exact::admit_text(&payload, text, bounds, storage))
                        .map_err(RowLayoutError::stopped)?,
                )
            }
            (ValueRef::Bytes(value), _) => {
                Value::bytes(value, bounds, storage).map_err(RowLayoutError::stopped)?
            }
            (ValueRef::JsonObject(bytes), _) => Value::JsonObject(
                filament_exact::JsonObject::from_json_text(
                    std::str::from_utf8(bytes).map_err(|_| malformed())?,
                    bounds,
                    storage,
                )
                .map_err(RowLayoutError::stopped)?,
            ),
            (ValueRef::Uuid(bytes), _) => Value::Uuid(uuid(bytes)?),
            (ValueRef::Timestamp(value), _) => Value::Timestamp(
                Timestamp::from_canonical_text(&value.to_string(), bounds)
                    .map_err(RowLayoutError::stopped)?,
            ),
            (ValueRef::Enumeration { ordinal, .. }, ValueType::Enum(shape)) => {
                let rank = u32::try_from(ordinal).map_err(|_| malformed())?;
                let variant = shape.variants().nth(rank as usize).ok_or_else(malformed)?;
                Value::Enum(EnumMember::construct(variant.clone(), rank))
            }
            (ValueRef::Reference(reference), _) => {
                let mut found = None;
                for candidate in self
                    .layout
                    .population_references()
                    .values()
                    .flatten()
                    .filter(|candidate| {
                        candidate.object().as_str() == reference.object()
                            && candidate.object_type() == reference.object_type()
                    })
                {
                    let identity = PackedLayout::reference_identity_bytes(candidate, bounds)?;
                    if identity == reference.identity_bytes() {
                        found = Some(candidate.clone());
                        break;
                    }
                }
                Value::Reference(found.ok_or_else(malformed)?)
            }
            (ValueRef::Optional { has_value }, ValueType::Option(payload)) => {
                let mut value = None;
                if has_value {
                    self.children(path, |path, child| {
                        value = Some(self.child_value(payload, path, child)?);
                        Ok(())
                    })?;
                }
                let payload = payload.payload().checked_copy(bounds, storage)
                    .map_err(RowLayoutError::stopped)?;
                into_stop(OptionValue::construct_admitted(payload, value, bounds, storage))
                .map_err(RowLayoutError::stopped)?
            }
            (ValueRef::Collection { .. }, ValueType::Collection(collection)) => {
                let mut values = Vec::new();
                self.children(path, |path, child| {
                    let value = self.child_value(collection.element(), path, child)?;
                    let count = child.multiplicity.map_or(1, std::num::NonZeroU64::get);
                    let count = usize::try_from(count).map_err(|_| malformed())?;
                    bounds
                        .check(
                            filament_exact::LimitKind::ValueOccurrences,
                            u64::try_from(values.len().saturating_add(count)).unwrap_or(u64::MAX),
                        )
                        .map_err(RowLayoutError::stopped)?;
                    values
                        .try_reserve(count)
                        .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                    for _ in 1..count {
                        values.push(value.checked_copy(bounds, storage).map_err(RowLayoutError::stopped)?);
                    }
                    values.push(value);
                    Ok(())
                })?;
                into_stop(filament_exact::form_collection(
                    collection, values, bounds, storage,
                ))
                .map_err(RowLayoutError::stopped)?
            }
            (ValueRef::Map { .. }, ValueType::Map(map)) => {
                let mut entries = Vec::new();
                let mut key = None;
                self.children(path, |path, child| {
                    match child.selector {
                        ValueSelector::Key(_) if key.is_none() => {
                            key = Some(self.child_value(map.key(), path, child)?)
                        }
                        ValueSelector::Mapped(_) => {
                            entries
                                .try_reserve(1)
                                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                            entries.push((
                                key.take().ok_or_else(malformed)?,
                                self.child_value(map.values(), path, child)?,
                            ));
                        }
                        _ => return Err(malformed()),
                    }
                    Ok(())
                })?;
                let map = map.checked_copy(bounds, storage).map_err(RowLayoutError::stopped)?;
                filament_exact::from_admitted_map(map, entries, bounds, storage)
                    .map_err(RowLayoutError::stopped)?
            }
            (
                ValueRef::Record { .. } | ValueRef::Tuple { .. } | ValueRef::Union { .. },
                ValueType::Composite(declaration),
            ) => self.composite(declaration, view, path)?,
            _ => return Err(malformed()),
        })
    }

    fn integer(&self, bytes: &[u8]) -> Result<Integer, RowLayoutError> {
        let text = std::str::from_utf8(bytes).map_err(|_| malformed())?;
        Integer::parse_canonical(text, self.ctx.bounds()).map_err(RowLayoutError::stopped)
    }

    fn rational(&self, numerator: &[u8], denominator: &[u8]) -> Result<Rational, RowLayoutError> {
        Rational::from_parts(
            &self.integer(numerator)?,
            &self.integer(denominator)?,
            self.ctx.bounds(),
        )
        .map_err(RowLayoutError::stopped)
    }

    fn children(
        &self,
        path: &mut Vec<ValueSelector>,
        mut visit: impl FnMut(&mut Vec<ValueSelector>, ValueChild<'_>) -> Result<(), RowLayoutError>,
    ) -> Result<(), RowLayoutError> {
        let mut children = Vec::new();
        self.layout
            .visit_children(self.row, self.field, path, |child| {
                children
                    .try_reserve(1)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                children.push(child);
                Ok(())
            })?;
        for child in children {
            visit(path, child)?;
        }
        Ok(())
    }

    fn child_value(
        &self,
        ty: &ValueType,
        path: &mut Vec<ValueSelector>,
        child: ValueChild<'_>,
    ) -> Result<Value, RowLayoutError> {
        path.try_reserve(1)
            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
        path.push(child.selector);
        let value = self.value(ty, child.value, path);
        path.pop();
        value
    }

    fn composite(
        &self,
        declaration: &filament_exact::NodeKey,
        view: ValueRef<'_>,
        path: &mut Vec<ValueSelector>,
    ) -> Result<Value, RowLayoutError> {
        let shape = self
            .layout
            .composite_shape(declaration)
            .ok_or_else(malformed)?;
        let bounds = self.ctx.bounds();
        let storage = self.ctx.builder();
        match (shape, view) {
            (PackedCompositeShape::Record(_), ValueRef::Record { .. }) => {
                let mut fields = Vec::new();
                self.children(path, |path, child| {
                    let field = child.member.ok_or_else(malformed)?;
                    let value = match child.value {
                        ValueRef::Absent => FieldValue::Absent,
                        ValueRef::Null => FieldValue::Null,
                        _ => FieldValue::Present(self.child_value(
                            field.value_type(),
                            path,
                            child,
                        )?),
                    };
                    fields.push(value);
                    Ok(())
                })?;
                into_stop(filament_exact::from_admitted_slots_vec(
                    declaration.clone(),
                    fields,
                    bounds,
                    storage,
                ))
                .map_err(RowLayoutError::stopped)
            }
            (PackedCompositeShape::Tuple(types), ValueRef::Tuple { .. }) => {
                let mut fields = Vec::new();
                self.children(path, |path, child| {
                    let ty = types.get(fields.len()).ok_or_else(malformed)?;
                    fields.push(FieldValue::Present(self.child_value(ty, path, child)?));
                    Ok(())
                })?;
                into_stop(filament_exact::from_admitted_slots_vec(
                    declaration.clone(),
                    fields,
                    bounds,
                    storage,
                ))
                .map_err(RowLayoutError::stopped)
            }
            (PackedCompositeShape::Union(union), ValueRef::Union { member, .. }) => {
                let ordinal = usize::try_from(member).map_err(|_| malformed())?;
                let member = union.get(ordinal).ok_or_else(malformed)?;
                let mut payload = Vec::new();
                self.children(path, |path, child| {
                    let ty = member
                        .positions()
                        .get(payload.len())
                        .ok_or_else(malformed)?;
                    payload.push(self.child_value(ty, path, child)?);
                    Ok(())
                })?;
                into_stop(filament_exact::UnionValue::construct_admitted(
                    member.member().ok_or_else(malformed)?.clone(),
                    payload,
                    bounds,
                    storage,
                ))
                .map_err(RowLayoutError::stopped)
            }
            _ => Err(malformed()),
        }
    }
}

fn uuid(octets: &[u8; 16]) -> Result<filament_exact::Uuid, RowLayoutError> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut text = [b'-'; 36];
    let mut offset = 0;
    for octet in octets {
        if matches!(offset, 8 | 13 | 18 | 23) {
            offset += 1;
        }
        text[offset] = HEX[usize::from(octet >> 4)];
        text[offset + 1] = HEX[usize::from(octet & 15)];
        offset += 2;
    }
    filament_exact::Uuid::from_canonical_text(std::str::from_utf8(&text).map_err(|_| malformed())?)
        .map_err(|_| malformed())
}
