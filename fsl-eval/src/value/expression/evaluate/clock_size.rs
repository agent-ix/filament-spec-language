// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evaluate FR-772's size over a placed clock collection without constructing
//! its selector set or treating a slot domain as a scalar Clock reference.

use super::{invariant, retain_scalar, Halt, Machine, NodeKind, NodeSource, Stop, Task, Undefined};
use filament_checked::model::timed::ClockPlaceStep;
use filament_exact::{NodeKey, Value, ValueType};
use fsl_semantics::model::object_environment::ClockCollectionStep;
use ix_trace_rs::implements;

enum Path<'a> {
    Field(&'a str),
    Source(&'a NodeKey),
    Reader(&'a [ClockCollectionStep]),
}

struct ClockSize<'a, N: NodeSource<'a>> {
    owner: N,
    operand: N,
    slots: &'a [N::Child],
    path: Path<'a>,
}

fn clock_size<'a, N: NodeSource<'a>>(node: N) -> Option<ClockSize<'a, N>> {
    let NodeKind::Size(operand) = node.kind() else {
        return None;
    };
    let operand = node.at(*operand);
    let ValueType::Collection(collection) = operand.value_type() else {
        return None;
    };
    match operand.kind() {
        NodeKind::PlaceReference {
            reference,
            place,
            slots,
        } => {
            let path = if let Some((projection, position)) = node.reader_point() {
                Path::Reader(projection.clock_size_path(position)?)
            } else {
                Path::Source(place)
            };
            Some(ClockSize {
                owner: operand.at(*reference),
                operand,
                slots,
                path,
            })
        }
        NodeKind::Field {
            operand: owner,
            field,
            ..
        } if node.reader_point().is_none()
            && matches!(collection.element(), ValueType::ClockReference)
            && matches!(operand.at(*owner).value_type(), ValueType::Reference(_)) =>
        {
            Some(ClockSize {
                owner: operand.at(*owner),
                operand,
                slots: &[],
                path: Path::Field(field.name()),
            })
        }
        _ => None,
    }
}

impl<'a, N: NodeSource<'a>> Machine<'a, '_, N> {
    /// Queue the object and actual outer selectors. The final slot is a count,
    /// so it has no evaluated selector of its own.
    #[implements("FR-230-AC-67", "FSpec-FR-772-AC-4")]
    pub(super) fn queue_clock_size(&mut self, node: N) -> Result<bool, Halt> {
        let Some(size) = clock_size(node) else {
            return Ok(false);
        };
        self.push_task(Task::Apply(node))?;
        for slot in size.slots.iter().rev() {
            let slot = size.operand.at(*slot);
            let selector = match slot.kind() {
                NodeKind::Index { index, .. } if slot.reader_point().is_none() => slot.at(*index),
                _ => slot,
            };
            self.push_task(Task::Eval(selector))?;
        }
        self.push_task(Task::Eval(size.owner))?;
        Ok(true)
    }

    /// Read only the live collection extent and retain an ordinary Integer.
    #[implements("FR-230-AC-67", "FSpec-FR-772-AC-4")]
    pub(super) fn apply_clock_size(&mut self, node: N) -> Result<Option<Value>, Halt> {
        let Some(size) = clock_size(node) else {
            return Ok(None);
        };
        let arity = size
            .slots
            .len()
            .checked_add(1)
            .ok_or_else(|| invariant("clock-size-arity-fits"))?;
        let (values, owners) = self.pop_many_owned(arity)?;
        for owner in owners {
            self.absorb_owner(owner);
        }
        let [Value::Reference(owner), selectors @ ..] = values.as_slice() else {
            return Err(invariant("clock-size-has-checked-owner"));
        };
        let objects = self.objects_for(size.operand)?;
        let types = self.world.types();
        let count = match size.path {
            Path::Field(field) => objects.clock_collection_size(
                types,
                owner,
                [ClockCollectionStep::Field(field), ClockCollectionStep::Slot],
                selectors,
                crate::value::compare_map_keys,
            ),
            Path::Reader(path) => objects.clock_collection_size(
                types,
                owner,
                path.iter().map(ClockCollectionStep::borrowed),
                selectors,
                crate::value::compare_map_keys,
            ),
            Path::Source(key) => {
                let place = self
                    .world
                    .graph()
                    .and_then(|graph| {
                        graph.timed_models().iter().find_map(|model| {
                            model
                                .place_nodes()
                                .iter()
                                .zip(model.clocks())
                                .find_map(|(node, place)| (node == key).then_some(place))
                        })
                    })
                    .ok_or_else(|| invariant("clock-size-place-is-checked"))?;
                let path = place.path().iter().map(|step| match step {
                    ClockPlaceStep::Field(name) => ClockCollectionStep::Field(name.as_str()),
                    ClockPlaceStep::Union(case) => ClockCollectionStep::Union(case.as_str()),
                    ClockPlaceStep::Slot(_) => ClockCollectionStep::Slot,
                });
                objects.clock_collection_size(types, owner, path, selectors, crate::value::compare_map_keys)
            }
        }
        .ok_or(Stop::Undefined(Undefined::NoElement))?;
        retain_scalar(Value::Integer(count), self.meter)
            .map(Some)
            .map_err(Halt::from)
    }
}
