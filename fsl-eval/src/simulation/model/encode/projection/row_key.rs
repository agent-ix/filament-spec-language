// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stream the checked C1 row through the original semantic key projection.

use std::cell::RefCell;

use filament_exact::{Decimal, IntegerArithmetic, ValueType};
use fsl_eval_kernel::row_view::{RowField, RowRef, ValueChild, ValueRef, ValueSelector};

use super::super::bounded::Bounded;
use super::*;
use crate::context::EvalContext;
use crate::simulation::model::{
    integer_arithmetic, packed::PreparedRowKey, ModelSystem, PackedLayout,
};
use crate::simulation::runtime_contract::{RowLayout, RowLayoutError, RowLayoutErrorCode};

const INVALID_ROW: ModelKeyError = ModelKeyError::Unsupported("invalid canonical row");

#[implements("FR-1097-AC-7", "FR-1097-AC-9", "FR-120-AC-4")]
pub(in crate::simulation::model::encode) fn project_row_state(
    sink: &mut Bounded<'_, '_>,
    system: &ModelSystem<'_>,
    layout: &PackedLayout,
    prepared: &PreparedRowKey,
    row: RowRef<'_>,
    ctx: &EvalContext<'_>,
) -> Result<(), crate::simulation::model::RowKeyExpansionError> {
    let typing = system.typing();
    if !typing.clock_counts.is_empty()
        || !typing.clock_bits.is_empty()
        || !typing.clock_sizes.is_empty()
    {
        return Err(ModelKeyError::Unsupported("packed clock identity").into());
    }
    let row = layout.canonical_row_view(row)?;
    let graph = layout.row_graph(row, ctx.bounds())?;
    let projection = RowProjection {
        layout,
        row,
        ctx,
        typing,
        layout_error: RefCell::new(None),
    };
    let names = &system.key_names;
    let result = state_envelope(sink, |sink| {
        map(sink, ArrayOrder::MapKeys, |sink| {
            for (ordinal, (population, objects)) in prepared.populations(layout).enumerate() {
                if let Some(graph) = &graph {
                    let ordinal = u32::try_from(ordinal).map_err(|_| INVALID_ROW)?;
                    if !projection.read(graph.state.is_listed(ordinal))? {
                        continue;
                    }
                }
                sink.visit()?;
                project_state_population(sink, population, names, |sink| {
                    for object in objects {
                        sink.visit()?;
                        let Some(variant) = projection.read(layout.variant(row, object.handle))?
                        else {
                            continue;
                        };
                        let fields = object.fields(variant.ordinal()).ok_or(INVALID_ROW)?;
                        let declaration = variant.declaration();
                        project_state_object(
                            sink,
                            &system.model,
                            population,
                            declaration,
                            object.key,
                            names,
                            |sink| {
                                project_state_record(sink, declaration, |sink| {
                                    for (field, handle) in fields {
                                        sink.visit()?;
                                        let value = projection.read(layout.read(row, handle))?;
                                        project_state_field(sink, &field.name, |sink| {
                                            projection.value(
                                                sink,
                                                handle,
                                                &[],
                                                value,
                                                &field.value_type,
                                                false,
                                            )
                                        })?;
                                    }
                                    Ok(())
                                })
                            },
                        )?;
                    }
                    Ok(())
                })?;
            }
            if let Some(graph) = &graph {
                if graph.state.extents().next().is_some() {
                    project_extent_map(sink, |sink| {
                        for extent in graph.state.extents() {
                            let declaration = graph
                                .relationships
                                .get(extent.relationship as usize)
                                .ok_or(INVALID_ROW)?;
                            project_extent(sink, declaration, extent.complete, |sink| {
                                for link in extent.instances() {
                                    let source = graph
                                        .references
                                        .get(link.source as usize)
                                        .ok_or(INVALID_ROW)?;
                                    let target = graph
                                        .references
                                        .get(link.target as usize)
                                        .ok_or(INVALID_ROW)?;
                                    project_link(sink, source, target, link.positions)?;
                                }
                                Ok(())
                            })?;
                        }
                        Ok(())
                    })?;
                }
            }
            Ok(())
        })
    });
    if let Some(error) = projection.layout_error.into_inner() {
        return Err(error.into());
    }
    Ok(result?)
}

struct RowProjection<'a, 'b> {
    layout: &'a PackedLayout,
    row: RowRef<'a>,
    ctx: &'a EvalContext<'b>,
    typing: Typing<'a>,
    // The original semantic projector uses ModelKeyError. A C1 refusal must
    // travel through its callbacks without losing the original typed cause.
    layout_error: RefCell<Option<RowLayoutError>>,
}

impl RowProjection<'_, '_> {
    fn read<T>(&self, result: Result<T, RowLayoutError>) -> Result<T, ModelKeyError> {
        result.map_err(|error| {
            self.layout_error.replace(Some(error));
            INVALID_ROW
        })
    }

    fn children<'a>(
        &'a self,
        field: &RowField,
        path: &[ValueSelector],
        mut visit: impl FnMut(ValueChild<'a>) -> Result<(), ModelKeyError>,
    ) -> Result<(), ModelKeyError> {
        let mut refused = None;
        let result = self.layout.visit_children(self.row, field, path, |child| {
            visit(child).map_err(|error| {
                refused = Some(error);
                RowLayoutError::new(RowLayoutErrorCode::InvalidPath)
            })
        });
        match refused {
            Some(error) => Err(error),
            None => self.read(result),
        }
    }

    fn child(
        &self,
        sink: &mut Bounded<'_, '_>,
        field: &RowField,
        path: &[ValueSelector],
        child: ValueChild<'_>,
        expected: &ValueType,
        normalize_decimal: bool,
    ) -> Result<(), ModelKeyError> {
        let mut selected = Vec::new();
        for selector in path.iter().copied().chain([child.selector]) {
            sink.pending(&mut selected, selector)?;
        }
        self.value(
            sink,
            field,
            &selected,
            child.value,
            expected,
            normalize_decimal,
        )
    }

    fn integer(&self, bytes: &[u8]) -> Result<Integer, ModelKeyError> {
        let decimal = std::str::from_utf8(bytes).map_err(|_| INVALID_ROW)?;
        Ok(Integer::parse_canonical(decimal, self.ctx.bounds())?)
    }

    fn value(
        &self,
        sink: &mut Bounded<'_, '_>,
        field: &RowField,
        path: &[ValueSelector],
        value: ValueRef<'_>,
        expected: &ValueType,
        normalize_decimal: bool,
    ) -> Result<(), ModelKeyError> {
        sink.visit()?;
        let scalar = match value {
            ValueRef::Absent | ValueRef::Null => return sink.scalar(Scalar::Null),
            ValueRef::Bool(value) => Value::Boolean(value),
            ValueRef::BoundedInteger { lower, offset } => Value::Integer(integer_arithmetic(
                IntegerArithmetic::Add(lower, &Integer::from(offset)),
                self.ctx,
            )?),
            ValueRef::Unsigned(value) => Value::Integer(Integer::parse_canonical(
                &value.to_string(),
                self.ctx.bounds(),
            )?),
            ValueRef::Integer(bytes) => Value::Integer(self.integer(bytes)?),
            ValueRef::Binary32Bits(bits) => Value::Float(filament_exact::IeeeValue::binary32(bits)),
            ValueRef::Binary64Bits(bits) => Value::Float(filament_exact::IeeeValue::binary64(bits)),
            ValueRef::Decimal { coefficient, scale } => Value::Decimal(Decimal::from_coefficient(
                self.integer(coefficient)?,
                scale,
                self.ctx.bounds(),
            )?),
            ValueRef::Rational {
                numerator,
                denominator,
            } => return self.rational(sink, numerator, denominator, None),
            ValueRef::Quantity {
                numerator,
                denominator,
                unit_identity,
            } => return self.rational(sink, numerator, denominator, Some(unit_identity)),
            ValueRef::Text(value) => {
                return scalar_member(sink, "text", "value", Scalar::Text(value))
            }
            ValueRef::String(value) => {
                return scalar_member(sink, "string", "value", Scalar::Text(value))
            }
            ValueRef::Bytes(bytes) => {
                return scalar_member(sink, "bytes", "value", Scalar::Bytes(bytes))
            }
            ValueRef::JsonObject(bytes) => {
                let text = std::str::from_utf8(bytes).map_err(|_| INVALID_ROW)?;
                return scalar_member(sink, "json_object", "value", Scalar::Text(text));
            }
            ValueRef::Timestamp(value) => {
                return scalar_member(
                    sink,
                    "timestamp",
                    "nanoseconds",
                    Scalar::Integer(&Integer::from(value)),
                )
            }
            ValueRef::Uuid(bytes) => {
                let mut spelling = [b'-'; 36];
                let mut octets = bytes.iter();
                for group in [0..8, 9..13, 14..18, 19..23, 24..36] {
                    for chunk in spelling[group].chunks_exact_mut(2) {
                        let byte = *octets.next().ok_or(INVALID_ROW)?;
                        let digits = b"0123456789abcdef";
                        chunk[0] = digits[usize::from(byte >> 4)];
                        chunk[1] = digits[usize::from(byte & 0x0f)];
                    }
                }
                let text = std::str::from_utf8(&spelling).map_err(|_| INVALID_ROW)?;
                return scalar_member(sink, "uuid", "value", Scalar::Text(text));
            }
            ValueRef::ClockReference { text, .. } => {
                return scalar_member(sink, "clock_reference", "place_id", Scalar::Text(text))
            }
            ValueRef::Reference(reference) => {
                return project_reference_parts(
                    sink,
                    |sink| reference.project_universe(sink),
                    reference.object_type(),
                    reference.object(),
                )
            }
            ValueRef::Enumeration { family, ordinal } => {
                let ValueType::Enum(shape) = expected else {
                    return Err(INVALID_ROW);
                };
                let rank = usize::try_from(ordinal)?;
                let variant = shape.variants().nth(rank).ok_or(INVALID_ROW)?;
                if self.layout.canonical_enum_family(variant.owner()) != Some(family) {
                    return Err(INVALID_ROW);
                }
                return project_enum(sink, self.typing, variant);
            }
            ValueRef::Optional { has_value } | ValueRef::FixedOptional { has_value } => {
                let ValueType::Option(option) = expected else {
                    return Err(INVALID_ROW);
                };
                return tagged(sink, "option", |sink| {
                    sink.name("value")?;
                    if has_value {
                        self.children(field, path, |child| {
                            self.child(
                                sink,
                                field,
                                path,
                                child,
                                option.payload(),
                                normalize_decimal,
                            )
                        })
                    } else {
                        sink.scalar(Scalar::Null)
                    }
                });
            }
            ValueRef::Collection { kind, .. } | ValueRef::FixedCollection { kind, .. } => {
                let ValueType::Collection(collection) = expected else {
                    return Err(INVALID_ROW);
                };
                let (tag, order) = collection_order(kind);
                return tagged(sink, tag, |sink| {
                    sink.name("elements")?;
                    sink.begin_array(order)?;
                    self.children(field, path, |child| {
                        for _ in 0..child.multiplicity.map_or(1, std::num::NonZeroU64::get) {
                            self.child(
                                sink,
                                field,
                                path,
                                child,
                                collection.element(),
                                normalize_decimal || !kind.is_ordered(),
                            )?;
                        }
                        Ok(())
                    })?;
                    sink.end_array()
                });
            }
            ValueRef::Map { .. } | ValueRef::FixedMap { .. } => {
                let ValueType::Map(map_type) = expected else {
                    return Err(INVALID_ROW);
                };
                return self.map(sink, field, path, map_type, normalize_decimal);
            }
            ValueRef::Record { .. } | ValueRef::Tuple { .. } | ValueRef::Union { .. } => {
                let ValueType::Composite(node) = expected else {
                    return Err(INVALID_ROW);
                };
                return self.composite(sink, field, path, value, node, normalize_decimal);
            }
            ValueRef::FixedWords(_)
            | ValueRef::Object(_)
            | ValueRef::Origin(_)
            | ValueRef::Variable(_)
            | ValueRef::Variant { .. }
            | ValueRef::Dynamic { .. } => {
                return Err(ModelKeyError::Unsupported("row key value domain"));
            }
        };
        project_value(sink, &scalar, self.typing, None, normalize_decimal)
    }

    fn rational(
        &self,
        sink: &mut Bounded<'_, '_>,
        numerator: &[u8],
        denominator: &[u8],
        unit: Option<&UnitId>,
    ) -> Result<(), ModelKeyError> {
        tagged(sink, "rational", |sink| {
            sink.name("numerator")?;
            sink.scalar(Scalar::Integer(&self.integer(numerator)?))?;
            sink.name("denominator")?;
            sink.scalar(Scalar::Integer(&self.integer(denominator)?))?;
            if let Some(unit) = unit {
                sink.name("unit")?;
                sink.scalar(Scalar::UnitText(unit))?;
            }
            Ok(())
        })
    }

    fn map(
        &self,
        sink: &mut Bounded<'_, '_>,
        field: &RowField,
        path: &[ValueSelector],
        map_type: &filament_exact::MapType,
        normalize_decimal: bool,
    ) -> Result<(), ModelKeyError> {
        map(sink, ArrayOrder::MapKeys, |sink| {
            let mut pending = None;
            self.children(field, path, |child| match child.selector {
                ValueSelector::Key(index) if pending.is_none() => {
                    pending = Some((index, child));
                    Ok(())
                }
                ValueSelector::Mapped(index) => {
                    let (key_index, key) = pending.take().ok_or(INVALID_ROW)?;
                    if key_index != index {
                        return Err(INVALID_ROW);
                    }
                    sink.begin_object()?;
                    sink.name("key")?;
                    self.child(sink, field, path, key, map_type.key(), true)?;
                    sink.name("value")?;
                    self.child(
                        sink,
                        field,
                        path,
                        child,
                        map_type.values(),
                        normalize_decimal,
                    )?;
                    sink.end_object()
                }
                _ => Err(INVALID_ROW),
            })?;
            if pending.is_some() {
                return Err(INVALID_ROW);
            }
            Ok(())
        })
    }

    fn composite(
        &self,
        sink: &mut Bounded<'_, '_>,
        field: &RowField,
        path: &[ValueSelector],
        value: ValueRef<'_>,
        declaration: &NodeKey,
        normalize_decimal: bool,
    ) -> Result<(), ModelKeyError> {
        if matches!(value, ValueRef::Record { .. }) {
            return tagged(sink, "record", |sink| {
                sink.name("name")?;
                super::declaration(sink, declaration)?;
                sink.name("fields")?;
                sink.begin_array(ArrayOrder::Retained)?;
                self.children(field, path, |child| {
                    let member = child.member.ok_or(INVALID_ROW)?;
                    project_state_field(sink, member.name(), |sink| {
                        self.child(
                            sink,
                            field,
                            path,
                            child,
                            member.value_type(),
                            normalize_decimal,
                        )
                    })
                })?;
                sink.end_array()
            });
        }
        let descriptor = self.typing.types.ok_or(INVALID_ROW)?;
        let shape = sink
            .composite(descriptor, declaration)?
            .ok_or(INVALID_ROW)?
            .shape();
        let (tag, member, components) = match (value, shape) {
            (ValueRef::Tuple { .. }, CompositeShape::Tuple(components)) => {
                ("tuple", None, components.as_slice())
            }
            (ValueRef::Union { member, .. }, CompositeShape::Union(members)) => {
                let active = members.get(usize::try_from(member)?).ok_or(INVALID_ROW)?;
                ("union", Some(active.identifier()), active.positions())
            }
            _ => return Err(INVALID_ROW),
        };
        tagged(sink, tag, |sink| {
            sink.name("name")?;
            super::declaration(sink, declaration)?;
            if let Some(member) = member {
                sink.name("member")?;
                sink.text(member)?;
            }
            sink.name("components")?;
            sink.begin_array(ArrayOrder::Retained)?;
            self.children(field, path, |child| {
                let ValueSelector::Element(index) = child.selector else {
                    return Err(INVALID_ROW);
                };
                let component = components.get(usize::try_from(index)?).ok_or(INVALID_ROW)?;
                self.child(sink, field, path, child, component, normalize_decimal)
            })?;
            sink.end_array()
        })
    }
}

fn scalar_member(
    sink: &mut Bounded<'_, '_>,
    tag: &str,
    member: &'static str,
    scalar: Scalar<'_>,
) -> Result<(), ModelKeyError> {
    tagged(sink, tag, |sink| {
        sink.name(member)?;
        sink.scalar(scalar)
    })
}
