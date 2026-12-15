// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission at the original Clock chooser's owned-data construction points.

use super::super::domain::values::Values;
use super::super::walk::stop;
use super::super::{ModelKeyError, ModelKeyExpansionError, BROKEN};
use filament_exact::{ClockPlaceReference, NodeKey, ObjectReference, Value};
use fsl_semantics::model::clock_reference::identity::{Decimal, SlotIndex};
use ix_trace_rs::implements;

pub(super) trait Access {
    type Error;
    fn work(&mut self, units: u64) -> Result<(), Self::Error>;
    fn bytes(&mut self, count: usize) -> Result<(), Self::Error>;
    fn text_compare(&mut self, left: &str, right: &str) -> Result<std::cmp::Ordering, Self::Error>;
    fn node_compare(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<std::cmp::Ordering, Self::Error>;
    fn clock_compare(
        &mut self,
        left: &ClockPlaceReference,
        right: &ClockPlaceReference,
    ) -> Result<std::cmp::Ordering, Self::Error>;
    fn usize_text(&mut self, value: usize) -> Result<String, Self::Error>;
    fn capacity<T>(&mut self, len: usize) -> Result<Vec<T>, Self::Error>;
    fn room<T>(&mut self, values: &mut Vec<T>, count: usize) -> Result<(), Self::Error>;
    fn decimal(&mut self, value: u64) -> Result<Decimal, Self::Error>;
    fn decimal_copy(&mut self, value: &Decimal) -> Result<Decimal, Self::Error>;
    fn node_copy(&mut self, value: &NodeKey) -> Result<NodeKey, Self::Error>;
    fn text(&mut self, value: &str) -> Result<String, Self::Error>;
    fn clock(&mut self, value: &ClockPlaceReference) -> Result<ClockPlaceReference, Self::Error>;
    fn clock_target(&mut self, value: &filament_exact::EffectiveId) -> Result<bool, Self::Error>;
    fn clock_from_object(
        &mut self,
        value: &ObjectReference,
    ) -> Result<Option<ClockPlaceReference>, Self::Error>;
}
pub(super) struct Plain<'allocation>(pub(super) &'allocation mut dyn filament_exact::Reservation);
impl Access for Plain<'_> {
    type Error = super::ClockDomainRefusal;
    fn work(&mut self, _: u64) -> Result<(), super::ClockDomainRefusal> {
        Ok(())
    }
    fn bytes(&mut self, _: usize) -> Result<(), super::ClockDomainRefusal> {
        Ok(())
    }
    fn text_compare(
        &mut self,
        left: &str,
        right: &str,
    ) -> Result<std::cmp::Ordering, super::ClockDomainRefusal> {
        Ok(left.cmp(right))
    }
    fn node_compare(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<std::cmp::Ordering, super::ClockDomainRefusal> {
        Ok(left.cmp(right))
    }
    fn clock_compare(
        &mut self,
        left: &ClockPlaceReference,
        right: &ClockPlaceReference,
    ) -> Result<std::cmp::Ordering, super::ClockDomainRefusal> {
        Ok(left.cmp(right))
    }
    fn usize_text(&mut self, value: usize) -> Result<String, super::ClockDomainRefusal> {
        Ok(value.to_string())
    }
    fn capacity<T>(&mut self, _: usize) -> Result<Vec<T>, super::ClockDomainRefusal> {
        Ok(Vec::new())
    }
    fn room<T>(&mut self, _: &mut Vec<T>, _: usize) -> Result<(), super::ClockDomainRefusal> {
        Ok(())
    }
    fn decimal(&mut self, value: u64) -> Result<Decimal, super::ClockDomainRefusal> {
        Ok(Decimal::from(value))
    }
    fn decimal_copy(&mut self, value: &Decimal) -> Result<Decimal, super::ClockDomainRefusal> {
        Ok(value.clone())
    }
    fn node_copy(&mut self, value: &NodeKey) -> Result<NodeKey, super::ClockDomainRefusal> {
        Ok(value.clone())
    }
    fn text(&mut self, value: &str) -> Result<String, super::ClockDomainRefusal> {
        Ok(value.to_owned())
    }
    fn clock(
        &mut self,
        value: &ClockPlaceReference,
    ) -> Result<ClockPlaceReference, super::ClockDomainRefusal> {
        Ok(value.clone())
    }
    fn clock_target(
        &mut self,
        value: &filament_exact::EffectiveId,
    ) -> Result<bool, super::ClockDomainRefusal> {
        Ok(fsl_semantics::model::clock_reference::is_clock_type(value))
    }
    #[implements("FR-1040-AC-13", "FR-226-AC-13")]
    fn clock_from_object(
        &mut self,
        value: &ObjectReference,
    ) -> Result<Option<ClockPlaceReference>, super::ClockDomainRefusal> {
        match ClockPlaceReference::new(
            value.universe().clone(),
            value.object().as_str(),
            &mut *self.0,
        ) {
            Ok(reference) => Ok(Some(reference)),
            Err(filament_exact::ClockPlaceReferenceError::Construction(_)) => Ok(None),
            Err(original) => Err(super::ClockDomainRefusal::NativeConstruction(original)),
        }
    }
}
pub(super) struct Funded<'a, 'owner>(pub(super) &'a mut Values<'owner>);
impl Funded<'_, '_> {
    fn required<T>(&mut self, value: Option<T>) -> Result<T, ModelKeyExpansionError> {
        value.ok_or_else(|| {
            self.0.stopped.take().unwrap_or_else(|| {
                crate::simulation::model::ModelKeyExpansionError::Expansion(stop(BROKEN))
            })
        })
    }
}
impl Access for Funded<'_, '_> {
    type Error = ModelKeyExpansionError;
    fn work(&mut self, units: u64) -> Result<(), Self::Error> {
        let result = self.0.work(units);
        self.required(result)
    }
    fn bytes(&mut self, count: usize) -> Result<(), Self::Error> {
        self.work(u64::try_from(count).map_err(|_| ModelKeyError::SizeOverflow)?)
    }
    fn text_compare(&mut self, left: &str, right: &str) -> Result<std::cmp::Ordering, Self::Error> {
        let (mut left, mut right) = (left.bytes(), right.bytes());
        loop {
            self.work(1)?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) => {
                    let order = left.cmp(&right);
                    if !order.is_eq() {
                        return Ok(order);
                    }
                }
                (None, None) => return Ok(std::cmp::Ordering::Equal),
                (None, Some(_)) => return Ok(std::cmp::Ordering::Less),
                (Some(_), None) => return Ok(std::cmp::Ordering::Greater),
            }
        }
    }
    fn node_compare(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<std::cmp::Ordering, Self::Error> {
        let order = self.0.node_order(left, right);
        self.required(order)
    }

    fn clock_compare(
        &mut self,
        left: &ClockPlaceReference,
        right: &ClockPlaceReference,
    ) -> Result<std::cmp::Ordering, Self::Error> {
        let order = self.node_compare(left.universe().root_type(), right.universe().root_type())?;
        if !order.is_eq() {
            return Ok(order);
        }
        self.text_compare(left.text(), right.text())
    }
    fn usize_text(&mut self, value: usize) -> Result<String, Self::Error> {
        let text = self.0.display(value);
        self.required(text)
    }

    #[implements("FR-226-AC-13")]
    fn capacity<T>(&mut self, len: usize) -> Result<Vec<T>, Self::Error> {
        let result = self.0.capacity(len);
        self.required(result)
    }
    fn room<T>(&mut self, values: &mut Vec<T>, count: usize) -> Result<(), Self::Error> {
        let result = self.0.room(values, count);
        self.required(result)
    }
    fn decimal(&mut self, value: u64) -> Result<Decimal, Self::Error> {
        let copied = self.0.clock_decimal(value);
        self.required(copied)
    }
    fn decimal_copy(&mut self, value: &Decimal) -> Result<Decimal, Self::Error> {
        let copied = self.0.clock_decimal_copy(value);
        self.required(copied)
    }

    fn node_copy(&mut self, value: &NodeKey) -> Result<NodeKey, Self::Error> {
        let result = self.0.node_copy_room(value);
        self.required(result)?;
        Ok(value.clone())
    }
    fn text(&mut self, value: &str) -> Result<String, Self::Error> {
        let result = self.0.text(value);
        self.required(result)
    }
    fn clock(&mut self, value: &ClockPlaceReference) -> Result<ClockPlaceReference, Self::Error> {
        let result = self.0.clock_copy(value);
        self.required(result)
    }
    fn clock_target(&mut self, value: &filament_exact::EffectiveId) -> Result<bool, Self::Error> {
        let result = self.0.is_clock_type(value);
        self.required(result)
    }
    fn clock_from_object(
        &mut self,
        value: &ObjectReference,
    ) -> Result<Option<ClockPlaceReference>, Self::Error> {
        let result = self.0.clock_from_object(value);
        self.required(result)
    }
}

#[implements("FR-226-AC-13")]
fn push<C: Access, T>(values: &mut Vec<T>, ready: T, access: &mut C) -> Result<(), C::Error> {
    access.work(1)?;
    access.room(values, 1)?;
    values.push(ready);
    Ok(())
}

#[implements("FR-226-AC-13")]
pub(super) fn clone_slots<C: Access>(
    slots: &[SlotIndex],
    access: &mut C,
) -> Result<Vec<SlotIndex>, C::Error> {
    let mut copied = access.capacity(slots.len())?;
    for slot in slots {
        access.work(1)?;
        let ready = SlotIndex {
            path_position: access.decimal_copy(&slot.path_position)?,
            index: access.decimal_copy(&slot.index)?,
        };
        push(&mut copied, ready, access)?;
    }
    Ok(copied)
}

#[implements("FR-230-AC-78")]
pub(super) fn sparse<'a, C: Access>(
    rows: &'a [super::super::domain::ClockTuples],
    node: &NodeKey,
    key: &str,
    population: &filament_checked::key::DeclarationKey,
    access: &mut C,
) -> Result<Option<&'a [Vec<u64>]>, C::Error> {
    for row in rows {
        access.work(1)?;
        if !access.node_compare(&row.template, node)?.is_eq()
            || !access.text_compare(&row.key, key)?.is_eq()
        {
            continue;
        }
        for target in row.populations.iter() {
            access.work(1)?;
            if declaration_equal(target, population, access)? {
                return Ok(Some(&row.tuples));
            }
        }
    }
    Ok(None)
}

#[implements("FR-226-AC-13", "FR-230-AC-78")]
pub(super) fn product<C: Access>(
    ranges: &[(Decimal, u64)],
    sparse: Option<&[Vec<u64>]>,
    access: &mut C,
) -> Result<Vec<Vec<SlotIndex>>, C::Error> {
    if let Some(slots) = sparse {
        let mut result = access.capacity(slots.len())?;
        for tuple in slots {
            access.work(1)?;
            let mut ready = access.capacity(tuple.len())?;
            for ((position, _), index) in ranges.iter().zip(tuple) {
                access.work(1)?;
                let slot = SlotIndex {
                    path_position: access.decimal_copy(position)?,
                    index: access.decimal(*index)?,
                };
                push(&mut ready, slot, access)?;
            }
            push(&mut result, ready, access)?;
        }
        return Ok(result);
    }
    if ranges.iter().any(|(_, max)| *max == 0) {
        return Ok(Vec::new());
    }
    let mut tuples = access.capacity(1)?;
    push(&mut tuples, Vec::new(), access)?;
    for (position, maximum) in ranges {
        access.work(1)?;
        let mut next = Vec::new();
        for prefix in &tuples {
            access.work(1)?;
            for index in 0..*maximum {
                access.work(1)?;
                let mut tuple = clone_slots(prefix, access)?;
                let ready = SlotIndex {
                    path_position: access.decimal_copy(position)?,
                    index: access.decimal(index)?,
                };
                push(&mut tuple, ready, access)?;
                push(&mut next, tuple, access)?;
            }
        }
        tuples = next;
    }
    Ok(tuples)
}

#[implements("FR-226-AC-13")]
pub(super) fn collect<C: Access>(
    value: &Value,
    references: &mut Vec<ClockPlaceReference>,
    work: &mut u128,
    limit: u64,
    access: &mut C,
) -> Result<Result<(), super::ClockDomainRefusal>, C::Error> {
    use super::ClockDomainRefusal;
    let mut pending = Vec::new();
    push(&mut pending, value, access)?;
    while let Some(value) = pending.pop() {
        access.work(1)?;
        let first_child = pending.len();
        match value {
            Value::ClockReference(reference) => {
                if let Err(stop) = super::charge_seed(work, limit) {
                    return Ok(Err(stop));
                }
                let ready = access.clock(reference)?;
                push(references, ready, access)?;
            }
            Value::Reference(reference) => {
                if access.clock_target(reference.object_type())? {
                    if let Err(stop) = super::charge_seed(work, limit) {
                        return Ok(Err(stop));
                    }
                    let Some(reference) = access.clock_from_object(reference)? else {
                        return Ok(Err(ClockDomainRefusal::InvalidAdmittedSeed));
                    };
                    push(references, reference, access)?;
                }
            }
            Value::Option(option) => {
                if let Some(payload) = option.payload() {
                    push(&mut pending, payload, access)?;
                }
            }
            Value::Collection(collection) => {
                access.work(1)?;
                let mut children = collection.elements().iter();
                loop {
                    access.work(1)?;
                    let Some(child) = children.next() else { break };
                    push(&mut pending, child, access)?;
                }
            }
            Value::Composite(composite) => {
                access.work(1)?;
                let mut slots = composite.slots().iter();
                loop {
                    access.work(1)?;
                    let Some(slot) = slots.next() else { break };
                    if let filament_exact::FieldValue::Present(value) = slot {
                        push(&mut pending, value, access)?;
                    }
                }
            }
            Value::Union(union) => {
                access.work(1)?;
                let mut payload = union.payload().iter();
                loop {
                    access.work(1)?;
                    let Some(child) = payload.next() else { break };
                    push(&mut pending, child, access)?;
                }
            }
            Value::Map(map) => {
                access.work(1)?;
                let mut entries = map.entries().iter();
                loop {
                    access.work(1)?;
                    let Some((_, value)) = entries.next() else {
                        break;
                    };
                    push(&mut pending, value, access)?;
                }
            }
            Value::Boolean(_)
            | Value::Integer(_)
            | Value::Rational(_)
            | Value::Decimal(_)
            | Value::Float(_)
            | Value::Quantity(_)
            | Value::Text(_)
            | Value::String(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::Uuid(_)
            | Value::Timestamp(_)
            | Value::Enum(_)
            | Value::Population(_)
            | Value::UnavailableSequenceOccurrence => {}
        }
        pending[first_child..].reverse();
    }
    Ok(Ok(()))
}

type RangesResult<E> = Result<Result<Vec<(Decimal, u64)>, super::ClockDomainRefusal>, E>;

#[implements("FR-226-AC-13")]
pub(super) fn ranges<C: Access>(
    path: &[fsl_semantics::model::clock_reference::identity::PathEntry],
    node: &NodeKey,
    selectors: Option<&super::ClockSelectorMaxima>,
    access: &mut C,
) -> RangesResult<C::Error> {
    use fsl_semantics::model::clock_reference::identity::PathEntry;
    let mut derived = None;
    if let Some(selectors) = selectors {
        for (candidate, maxima) in selectors.iter() {
            access.work(1)?;
            if access.node_compare(candidate, node)?.is_eq() {
                derived = Some(maxima);
                break;
            }
        }
    }
    let mut slot = 0usize;
    let mut ranges = Vec::new();
    for (position, entry) in path.iter().enumerate() {
        access.work(1)?;
        let PathEntry::Collection { shape, .. } = entry else {
            continue;
        };
        let maximum = match derived.and_then(|maxima| maxima.get(slot)).copied() {
            Some(maximum) => maximum,
            None => match &shape.maximum {
                Some(declared) => {
                    access.bytes(declared.as_str().len())?;
                    match declared.as_str().parse::<u64>() {
                        Ok(maximum) => maximum,
                        Err(_) => {
                            return Ok(Err(super::ClockDomainRefusal::UnparseableMaximum {
                                clock: access.node_copy(node)?,
                                maximum: access.text(declared.as_str())?,
                            }))
                        }
                    }
                }
                None => {
                    return Ok(Err(super::ClockDomainRefusal::UnboundedSlot {
                        clock: access.node_copy(node)?,
                        slot,
                    }))
                }
            },
        };
        slot += 1;
        let position = match u64::try_from(position) {
            Ok(position) => position,
            Err(_) => {
                return Ok(Err(super::ClockDomainRefusal::UnparseableMaximum {
                    clock: access.node_copy(node)?,
                    maximum: access.usize_text(position)?,
                }))
            }
        };
        let ready = (access.decimal(position)?, maximum);
        push(&mut ranges, ready, access)?;
    }
    Ok(Ok(ranges))
}

pub(super) fn sort<C: Access>(
    references: &mut [ClockPlaceReference],
    access: &mut C,
) -> Result<(), C::Error> {
    for at in 1..references.len() {
        let mut next = at;
        while next != 0 {
            access.work(1)?;
            if !access
                .clock_compare(&references[next - 1], &references[next])?
                .is_gt()
            {
                break;
            }
            access.work(1)?;
            references.swap(next - 1, next);
            next -= 1;
        }
    }
    Ok(())
}

#[implements("FR-226-AC-13")]
pub(super) fn insert<C: Access>(
    seen: &mut Vec<ClockPlaceReference>,
    reference: &ClockPlaceReference,
    access: &mut C,
) -> Result<bool, C::Error> {
    for existing in seen.iter() {
        access.work(1)?;
        if access.clock_compare(existing, reference)?.is_eq() {
            return Ok(false);
        }
    }
    let ready = access.clock(reference)?;
    push(seen, ready, access)?;
    Ok(true)
}

fn declaration_equal<C: Access>(
    left: &filament_checked::key::DeclarationKey,
    right: &filament_checked::key::DeclarationKey,
    access: &mut C,
) -> Result<bool, C::Error> {
    Ok(access.text_compare(&left.package, &right.package)?.is_eq()
        && access.text_compare(&left.node, &right.node)?.is_eq())
}
pub(super) fn universe_keys<'a, C: Access>(
    universes: &'a std::collections::BTreeMap<filament_checked::key::DeclarationKey, Vec<String>>,
    population: &filament_checked::key::DeclarationKey,
    access: &mut C,
) -> Result<Option<&'a Vec<String>>, C::Error> {
    for (key, keys) in universes {
        access.work(1)?;
        if declaration_equal(key, population, access)? {
            return Ok(Some(keys));
        }
    }
    Ok(None)
}
pub(super) fn initial_object<'a, C: Access>(
    states: &'a [super::super::ModelSimState],
    population: &filament_checked::key::DeclarationKey,
    key: &str,
    access: &mut C,
) -> Result<Option<&'a std::sync::Arc<fsl_semantics::model::state::StateObject>>, C::Error> {
    for state in states {
        access.work(1)?;
        for (candidate, objects) in &state.state().populations {
            access.work(1)?;
            if !declaration_equal(candidate, population, access)? {
                continue;
            }
            for (candidate, object) in objects.iter() {
                access.work(1)?;
                if access.text_compare(candidate, key)?.is_eq() {
                    return Ok(Some(object));
                }
            }
            break;
        }
    }
    Ok(None)
}
