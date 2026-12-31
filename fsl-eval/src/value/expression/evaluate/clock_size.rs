// SPDX-License-Identifier: AGPL-3.0-or-later
//! The size of an admitted clock slot domain in its original observation.

use super::{invariant, Halt, Machine, NodeKind, NodeSource, Task, Undefined};
use crate::context::EvalContext;
use crate::value::stop::{admit_occurrences, undefined};
use filament_eval::FamilyResult;
use filament_exact::{compare_keys_bounded, Integer, NodeKey, Value, ValueType};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use fsl_semantics::model::object_environment::ClockSizeShape;
use ix_trace_rs::implements;
use std::borrow::Cow;
use std::cmp::Ordering;

struct ClockSize<'a, N: NodeSource<'a>> {
    owner: N,
    operand: N,
    slots: &'a [N::Child],
    place: Cow<'a, NodeKey>,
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
        } => Some(ClockSize {
            owner: operand.at(*reference),
            operand,
            slots,
            place: Cow::Borrowed(place),
        }),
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
                place: Cow::Owned(field.declaration()),
            })
        }
        _ => None,
    }
}

#[derive(Debug)]
struct MissingClockSizeShape;

impl CatalogCoded for MissingClockSizeShape {
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("invalid_runtime_input", "missing-member")
    }

    fn catalog_fields(&self) -> Option<std::collections::BTreeMap<&'static str, String>> {
        None
    }
}

fn compare_scalar_keys(left: &Value, right: &Value, ctx: &EvalContext<'_>) -> Result<bool, Halt> {
    if let (Value::Float(left), Value::Float(right)) = (left, right) {
        ctx.bounds().poll()?;
        return Ok(
            left.width() == right.width() && left.total_order_key() == right.total_order_key()
        );
    }
    let order = compare_keys_bounded(left, right, ctx.bounds())?;
    Ok(order.is_some_and(Ordering::is_eq))
}

fn select_shape<'a>(
    mut shape: &'a ClockSizeShape,
    selectors: &[Value],
    ctx: &EvalContext<'_>,
) -> Result<Option<&'a ClockSizeShape>, Halt> {
    for selector in selectors {
        ctx.bounds().poll()?;
        let selected = match (shape, selector) {
            (ClockSizeShape::Positions(_), Value::Integer(index)) => {
                Some(shape.position(index).map_err(undefined)?)
            }
            (ClockSizeShape::Entries(entries), selector) => {
                let mut selected = None;
                for (held, value) in entries {
                    if compare_scalar_keys(held, selector, ctx)? {
                        selected = Some(value);
                        break;
                    }
                }
                selected
            }
            _ => None,
        };
        let Some(selected) = selected else {
            return Ok(None);
        };
        shape = selected;
    }
    Ok(Some(shape))
}

impl<'a, N: NodeSource<'a>> Machine<'a, '_, '_, N> {
    /// Queue the object and actual outer selectors. The final slot gives the
    /// collection extent and has no evaluated selector of its own.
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

    /// Read the live shape under the evaluation's own context.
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
        let values = self.pop_many(arity)?;
        let [Value::Reference(owner), selectors @ ..] = values.as_slice() else {
            return Err(invariant("clock-size-has-checked-owner"));
        };
        let objects = self.objects_for(size.operand)?;
        // The slot table lookup compares only the control key's variant.
        // Admit a complete visit over its bounded table before the lookup.
        admit_occurrences(
            self.ctx.bounds(),
            u64::try_from(objects.clock_slot_rows())
                .map_or(u64::MAX, |rows| rows.saturating_add(1)),
        )?;
        for row in objects.clock_size_observations() {
            self.ctx.bounds().poll()?;
            if row.owner != *owner || row.place != *size.place {
                continue;
            }
            let count = match select_shape(&row.shape, selectors, self.ctx)? {
                Some(ClockSizeShape::Count(count)) => Integer::from(*count),
                Some(ClockSizeShape::OptionalSlots(slots)) => Integer::from(slots.len()),
                Some(ClockSizeShape::MapKeys(keys)) => Integer::from(keys.len()),
                _ => return Err(undefined(Undefined::NoElement).into()),
            };
            return Ok(Some(Value::Integer(count)));
        }
        Err(Halt::Family(FamilyResult::Refused(Box::new(
            MissingClockSizeShape,
        ))))
    }
}
