// SPDX-License-Identifier: AGPL-3.0-or-later
//! The size of an admitted clock slot domain in its original observation.

use super::{
    invariant, native_allocation_halt, retain_scalar, Halt, Machine, NodeKind, NodeSource, Stop,
    Task, Undefined,
};
use filament_eval::FamilyResult;
use filament_exact::{
    Charge, ChargePoint, Integer, Meter, NodeKey, Value, ValueFundingError, ValueFundingRequest,
    ValueType,
};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use fsl_semantics::model::object_environment::ClockSizeShape;
use ix_trace_rs::implements;
use std::borrow::Cow;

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

fn funded_work(meter: &mut Meter, request: ValueFundingRequest) -> Result<(), Halt> {
    let units = match request {
        ValueFundingRequest::Work { units } => units,
        ValueFundingRequest::InitializePayload { initialized_bytes } => initialized_bytes as u64,
        ValueFundingRequest::Reserve { bytes } => bytes as u64,
        ValueFundingRequest::InitializeInteger {
            initialized_limbs32,
            ..
        } => initialized_limbs32 as u64,
    };
    meter
        .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::from(units)))
        .map_err(Stop::from)?;
    Ok(())
}

fn funding_failure(error: ValueFundingError<Halt>) -> Halt {
    match error {
        ValueFundingError::Policy(stop) => stop,
        ValueFundingError::Allocation { requested } | ValueFundingError::Capacity { requested } => {
            native_allocation_halt(requested)
        }
    }
}

fn select_shape<'a>(
    mut shape: &'a ClockSizeShape,
    selectors: &[Value],
    meter: &mut Meter,
) -> Result<Option<&'a ClockSizeShape>, Halt> {
    for selector in selectors {
        super::charge_visit(meter)?;
        let selected = match (shape, selector) {
            (ClockSizeShape::Positions(positions), Value::Integer(index)) => index
                .to_u64()
                .and_then(|index| usize::try_from(index).ok())
                .and_then(|index| positions.get(index)),
            (ClockSizeShape::Entries(entries), selector) => {
                let mut selected = None;
                for (held, value) in entries {
                    let same = match (held, selector) {
                        (Value::Float(left), Value::Float(right)) => {
                            super::charge_visit(meter)?;
                            left.total_order_key() == right.total_order_key()
                        }
                        _ => filament_exact::compare_keys_with_funding(
                            held,
                            selector,
                            &mut |request| funded_work(meter, request),
                        )
                        .map_err(funding_failure)?
                        .is_some_and(|order| order.is_eq()),
                    };
                    if same {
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

impl<'a, N: NodeSource<'a>> Machine<'a, '_, N> {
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

    /// Read the live shape under the same evaluator meter on both routes.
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
        // The slot table lookup compares only the control key's variant.
        // Admit a complete visit over its bounded table before the lookup.
        funded_work(
            self.meter,
            ValueFundingRequest::Work {
                units: objects.clock_slot_rows().saturating_add(1) as u64,
            },
        )?;
        for row in objects.clock_size_observations() {
            super::charge_visit(self.meter)?;
            if !row
                .owner
                .compare_with_funding(owner, &mut |request| funded_work(self.meter, request))
                .map_err(funding_failure)?
                .is_eq()
            {
                continue;
            }
            if !row
                .place
                .compare_with_funding(size.place.as_ref(), &mut |request| {
                    funded_work(self.meter, request)
                })
                .map_err(funding_failure)?
                .is_eq()
            {
                continue;
            }
            let count = match select_shape(&row.shape, selectors, self.meter)? {
                Some(ClockSizeShape::Count(count)) => Integer::from(*count),
                Some(ClockSizeShape::OptionalSlots(slots)) => Integer::from(slots.len()),
                Some(ClockSizeShape::MapKeys(keys)) => Integer::from(keys.len()),
                _ => return Err(Stop::Undefined(Undefined::NoElement).into()),
            };
            return retain_scalar(Value::Integer(count), self.meter)
                .map(Some)
                .map_err(Halt::from);
        }
        Err(Halt::Family(FamilyResult::Refused(Box::new(
            MissingClockSizeShape,
        ))))
    }
}
