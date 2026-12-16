// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical projection of selected shapes at their original typed members.

use super::{
    project_clock_shell, project_value, tagged, ArrayOrder, ClockPlaceStep, CompositeShape,
    FieldValue, Placeholder, Scalar, StateField, StateObject, Typing, Value, ValueSink,
};
use crate::simulation::model::clock_size::collection_kind;
use filament_exact::MapValue;
use ix_trace_rs::implements;

pub(super) fn has_sized_records<S: ValueSink>(
    sink: &mut S,
    typing: Typing<'_>,
    object: &StateObject,
    field: &StateField,
) -> Result<bool, S::Error> {
    for selection in typing.clock_sizes {
        sink.visit()?;
        if selection.needs_snapshot_shape()
            && sink.declaration_equal(selection.field.field(), &field.key)?
            && sink.field(object, &selection.cell)?.is_some()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

#[implements("FR-230-AC-67", "FSpec-FR-181-AC-25")]
pub(super) fn project_sized_records<S: ValueSink>(
    sink: &mut S,
    value: &Value,
    typing: Typing<'_>,
    object: &StateObject,
    field: &StateField,
    placeholder: Option<&Placeholder<'_>>,
) -> Result<(), S::Error> {
    let Value::Collection(records) = value else {
        return sink.scalar(Scalar::Unencodable(
            "a selected clock sequence holds no records",
        ));
    };
    let (tag, order) = super::collection_order(records.collection_type().kind());
    let unordered = !records.collection_type().kind().is_ordered();
    tagged(sink, tag, |sink| {
        sink.name("elements")?;
        sink.begin_array(order)?;
        for (index, value) in records.elements().iter().enumerate() {
            sink.visit()?;
            let Value::Composite(record) = value else {
                return sink.scalar(Scalar::Unencodable(
                    "a selected clock sequence element is not a record",
                ));
            };
            let Some(types) = typing.types else {
                return sink.scalar(Scalar::Unencodable("no selected clock record declaration"));
            };
            let Some(CompositeShape::Record(fields)) = sink
                .composite(types, record.declaration())?
                .map(|row| row.shape())
            else {
                return sink.scalar(Scalar::Unencodable("no selected clock record declaration"));
            };
            let Some(order) = typing
                .record_orders
                .and_then(|orders| orders.get(record.declaration()))
            else {
                return sink.scalar(Scalar::Unencodable("no order for a selected clock record"));
            };
            tagged(sink, "record", |sink| {
                sink.name("name")?;
                sink.scalar(Scalar::DeclarationNode(record.declaration()))?;
                sink.name("fields")?;
                sink.begin_array(ArrayOrder::Retained)?;
                for name in order {
                    sink.visit()?;
                    if let Some(position) = fields.iter().position(|field| field.name() == name) {
                        sink.begin_object()?;
                        sink.name("name")?;
                        sink.text(name)?;
                        sink.name("value")?;
                        match &record.slots()[position] {
                            FieldValue::Present(value) => {
                                project_value(sink, value, typing, placeholder, unordered)?
                            }
                            FieldValue::Absent | FieldValue::Null => sink.scalar(Scalar::Null)?,
                        }
                        sink.end_object()?;
                        continue;
                    }
                    for selected in typing.clock_sizes {
                        sink.visit()?;
                        let [_, _, ClockPlaceStep::Field(member), ClockPlaceStep::Slot(slot)] =
                            selected.field.path()
                        else {
                            continue;
                        };
                        if member != name
                            || !sink.declaration_equal(selected.field.field(), &field.key)?
                        {
                            continue;
                        }
                        let Some(shape) = sink.field(object, &selected.cell)? else {
                            continue;
                        };
                        let Value::Collection(rows) = &*shape else {
                            return sink.scalar(Scalar::Unencodable(
                                "a selected clock member has no positional shape",
                            ));
                        };
                        let Some(row) = rows.elements().get(index) else {
                            return sink.scalar(Scalar::Unencodable(
                                "a selected clock member has no held shape",
                            ));
                        };
                        sink.begin_object()?;
                        sink.name("name")?;
                        sink.text(name)?;
                        sink.name("value")?;
                        project_row(sink, row, *slot)?;
                        sink.end_object()?;
                        break;
                    }
                }
                sink.end_array()
            })?;
        }
        sink.end_array()
    })
}

fn project_row<S: ValueSink>(
    sink: &mut S,
    row: &Value,
    shape: filament_checked::model::timed::ClockCollectionShape,
) -> Result<(), S::Error> {
    let (tag, order) = super::collection_order(collection_kind(shape));
    match row {
        Value::Integer(count) => {
            let Some(count) = count.to_u64() else {
                return sink.scalar(Scalar::Unencodable("an invalid clock collection count"));
            };
            tagged(sink, tag, |sink| {
                sink.name("elements")?;
                sink.begin_array(ArrayOrder::Retained)?;
                for _ in 0..count {
                    sink.visit()?;
                    project_clock_shell(sink)?;
                }
                sink.end_array()
            })
        }
        Value::Collection(bits) => tagged(sink, tag, |sink| {
            sink.name("elements")?;
            sink.begin_array(order)?;
            for bit in bits.elements() {
                sink.visit()?;
                tagged(sink, "option", |sink| {
                    sink.name("value")?;
                    match bit {
                        Value::Boolean(true) => project_clock_shell(sink),
                        Value::Boolean(false) => sink.scalar(Scalar::Null),
                        _ => sink.scalar(Scalar::Unencodable("an invalid clock occupancy bit")),
                    }
                })?;
            }
            sink.end_array()
        }),
        _ => sink.scalar(Scalar::Unencodable(
            "an invalid selected clock collection shape",
        )),
    }
}

#[implements("FR-230-AC-67", "FSpec-FR-181-AC-25")]
pub(super) fn project_clock_map<S: ValueSink>(
    sink: &mut S,
    map: &MapValue,
    typing: Typing<'_>,
    placeholder: Option<&Placeholder<'_>>,
) -> Result<(), S::Error> {
    tagged(sink, "map", |sink| {
        sink.name("entries")?;
        sink.begin_array(ArrayOrder::MapKeys)?;
        for (key, occupancy) in map.entries() {
            sink.visit()?;
            if sink.wants_sort_keys() {
                sink.sort_key(key, true)?;
            }
            sink.begin_object()?;
            sink.name("key")?;
            project_value(sink, key, typing, placeholder, true)?;
            sink.name("value")?;
            if matches!(occupancy, Value::Boolean(true)) {
                project_clock_shell(sink)?;
            } else {
                sink.scalar(Scalar::Unencodable("an invalid bare clock map entry"))?;
            }
            sink.end_object()?;
        }
        sink.end_array()
    })
}
