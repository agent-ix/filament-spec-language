// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission at the original Clock chooser's owned-data construction points.
//!
//! Every loop polls the route's cancellation; every buffer it grows and every
//! identity it copies is reserved from the route's storage first.

use super::super::domain::values::Values;
use super::super::walk::stop;
use super::super::{ModelKeyExpansionError, BROKEN};
use filament_exact::{ClockPlaceReference, NodeKey, ObjectReference, Value};
use fsl_semantics::model::clock_reference::identity::{Decimal, SlotIndex};
use ix_trace_rs::implements;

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
impl Funded<'_, '_> {
    fn poll(&mut self) -> Result<(), ModelKeyExpansionError> {
        let result = self.0.poll();
        self.required(result)
    }
    fn text_compare(
        &mut self,
        left: &str,
        right: &str,
    ) -> Result<std::cmp::Ordering, ModelKeyExpansionError> {
        self.poll()?;
        Ok(left.cmp(right))
    }
    fn node_compare(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<std::cmp::Ordering, ModelKeyExpansionError> {
        let order = self.0.node_order(left, right);
        self.required(order)
    }

    fn clock_compare(
        &mut self,
        left: &ClockPlaceReference,
        right: &ClockPlaceReference,
    ) -> Result<std::cmp::Ordering, ModelKeyExpansionError> {
        let order = self.node_compare(left.universe().root_type(), right.universe().root_type())?;
        if !order.is_eq() {
            return Ok(order);
        }
        self.text_compare(left.text(), right.text())
    }
    fn usize_text(&mut self, value: usize) -> Result<String, ModelKeyExpansionError> {
        let text = self.0.display(value);
        self.required(text)
    }

    #[implements("FR-226-AC-13")]
    fn capacity<T>(&mut self, len: usize) -> Result<Vec<T>, ModelKeyExpansionError> {
        let result = self.0.capacity(len);
        self.required(result)
    }
    fn room<T>(&mut self, values: &mut Vec<T>, count: usize) -> Result<(), ModelKeyExpansionError> {
        let result = self.0.room(values, count);
        self.required(result)
    }
    fn decimal(&mut self, value: u64) -> Result<Decimal, ModelKeyExpansionError> {
        let copied = self.0.clock_decimal(value);
        self.required(copied)
    }
    fn decimal_copy(&mut self, value: &Decimal) -> Result<Decimal, ModelKeyExpansionError> {
        let copied = self.0.clock_decimal_copy(value);
        self.required(copied)
    }

    fn node_copy(&mut self, value: &NodeKey) -> Result<NodeKey, ModelKeyExpansionError> {
        let result = self.0.node_copy_room(value);
        self.required(result)?;
        Ok(value.clone())
    }
    fn text(&mut self, value: &str) -> Result<String, ModelKeyExpansionError> {
        let result = self.0.text(value);
        self.required(result)
    }
    fn clock(
        &mut self,
        value: &ClockPlaceReference,
    ) -> Result<ClockPlaceReference, ModelKeyExpansionError> {
        let result = self.0.clock_copy(value);
        self.required(result)
    }
    fn clock_target(
        &mut self,
        value: &filament_exact::EffectiveId,
    ) -> Result<bool, ModelKeyExpansionError> {
        let result = self.0.is_clock_type(value);
        self.required(result)
    }
    fn clock_from_object(
        &mut self,
        value: &ObjectReference,
    ) -> Result<Option<ClockPlaceReference>, ModelKeyExpansionError> {
        let result = self.0.clock_from_object(value);
        self.required(result)
    }
}

#[implements("FR-226-AC-13")]
fn push<T>(
    values: &mut Vec<T>,
    ready: T,
    access: &mut Funded<'_, '_>,
) -> Result<(), ModelKeyExpansionError> {
    access.room(values, 1)?;
    values.push(ready);
    Ok(())
}

#[implements("FR-226-AC-13")]
pub(super) fn clone_slots(
    slots: &[SlotIndex],
    access: &mut Funded<'_, '_>,
) -> Result<Vec<SlotIndex>, ModelKeyExpansionError> {
    let mut copied = access.capacity(slots.len())?;
    for slot in slots {
        access.poll()?;
        let ready = SlotIndex {
            path_position: access.decimal_copy(&slot.path_position)?,
            index: access.decimal_copy(&slot.index)?,
        };
        push(&mut copied, ready, access)?;
    }
    Ok(copied)
}

#[implements("FR-230-AC-78")]
pub(super) fn sparse<'a>(
    rows: &'a [super::super::domain::ClockTuples],
    node: &NodeKey,
    key: &str,
    population: &filament_checked::key::DeclarationKey,
    access: &mut Funded<'_, '_>,
) -> Result<Option<&'a [Vec<u64>]>, ModelKeyExpansionError> {
    for row in rows {
        access.poll()?;
        if !access.node_compare(&row.template, node)?.is_eq()
            || !access.text_compare(&row.key, key)?.is_eq()
        {
            continue;
        }
        for target in row.populations.iter() {
            access.poll()?;
            if declaration_equal(target, population, access)? {
                return Ok(Some(&row.tuples));
            }
        }
    }
    Ok(None)
}

#[implements("FR-226-AC-13", "FR-230-AC-78")]
pub(super) fn product(
    ranges: &[(Decimal, u64)],
    sparse: Option<&[Vec<u64>]>,
    access: &mut Funded<'_, '_>,
) -> Result<Vec<Vec<SlotIndex>>, ModelKeyExpansionError> {
    if let Some(slots) = sparse {
        let mut result = access.capacity(slots.len())?;
        for tuple in slots {
            access.poll()?;
            let mut ready = access.capacity(tuple.len())?;
            for ((position, _), index) in ranges.iter().zip(tuple) {
                access.poll()?;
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
        access.poll()?;
        let mut next = Vec::new();
        for prefix in &tuples {
            access.poll()?;
            for index in 0..*maximum {
                access.poll()?;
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
pub(super) fn collect(
    value: &Value,
    references: &mut Vec<ClockPlaceReference>,
    work: &mut u128,
    limit: u64,
    access: &mut Funded<'_, '_>,
) -> Result<Result<(), super::ClockDomainRefusal>, ModelKeyExpansionError> {
    use super::ClockDomainRefusal;
    let mut pending = Vec::new();
    push(&mut pending, value, access)?;
    while let Some(value) = pending.pop() {
        access.poll()?;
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
                let mut children = collection.elements().iter();
                loop {
                    access.poll()?;
                    let Some(child) = children.next() else { break };
                    push(&mut pending, child, access)?;
                }
            }
            Value::Composite(composite) => {
                let mut slots = composite.slots().iter();
                loop {
                    access.poll()?;
                    let Some(slot) = slots.next() else { break };
                    if let filament_exact::FieldValue::Present(value) = slot {
                        push(&mut pending, value, access)?;
                    }
                }
            }
            Value::Union(union) => {
                let mut payload = union.payload().iter();
                loop {
                    access.poll()?;
                    let Some(child) = payload.next() else { break };
                    push(&mut pending, child, access)?;
                }
            }
            Value::Map(map) => {
                let mut entries = map.entries().iter();
                loop {
                    access.poll()?;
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
pub(super) fn ranges(
    path: &[fsl_semantics::model::clock_reference::identity::PathEntry],
    node: &NodeKey,
    selectors: Option<&super::ClockSelectorMaxima>,
    access: &mut Funded<'_, '_>,
) -> RangesResult<ModelKeyExpansionError> {
    use fsl_semantics::model::clock_reference::identity::PathEntry;
    let mut derived = None;
    if let Some(selectors) = selectors {
        for (candidate, maxima) in selectors.iter() {
            access.poll()?;
            if access.node_compare(candidate, node)?.is_eq() {
                derived = Some(maxima);
                break;
            }
        }
    }
    let mut slot = 0usize;
    let mut ranges = Vec::new();
    for (position, entry) in path.iter().enumerate() {
        access.poll()?;
        let PathEntry::Collection { shape, .. } = entry else {
            continue;
        };
        let maximum = match derived.and_then(|maxima| maxima.get(slot)).copied() {
            Some(maximum) => maximum,
            None => match &shape.maximum {
                Some(declared) => {
                    access.poll()?;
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

pub(super) fn sort(
    references: &mut [ClockPlaceReference],
    access: &mut Funded<'_, '_>,
) -> Result<(), ModelKeyExpansionError> {
    for at in 1..references.len() {
        let mut next = at;
        while next != 0 {
            access.poll()?;
            if !access
                .clock_compare(&references[next - 1], &references[next])?
                .is_gt()
            {
                break;
            }
            access.poll()?;
            references.swap(next - 1, next);
            next -= 1;
        }
    }
    Ok(())
}

#[implements("FR-226-AC-13")]
pub(super) fn insert(
    seen: &mut Vec<ClockPlaceReference>,
    reference: &ClockPlaceReference,
    access: &mut Funded<'_, '_>,
) -> Result<bool, ModelKeyExpansionError> {
    let (mut low, mut high) = (0, seen.len());
    while low < high {
        let middle = low + (high - low) / 2;
        match access.clock_compare(&seen[middle], reference)? {
            std::cmp::Ordering::Less => low = middle + 1,
            std::cmp::Ordering::Greater => high = middle,
            std::cmp::Ordering::Equal => return Ok(false),
        }
    }
    let ready = access.clock(reference)?;
    access.room(seen, 1)?;
    seen.insert(low, ready);
    Ok(true)
}

fn declaration_equal(
    left: &filament_checked::key::DeclarationKey,
    right: &filament_checked::key::DeclarationKey,
    access: &mut Funded<'_, '_>,
) -> Result<bool, ModelKeyExpansionError> {
    Ok(access.text_compare(&left.package, &right.package)?.is_eq()
        && access.text_compare(&left.node, &right.node)?.is_eq())
}
pub(super) fn universe_keys<'a>(
    universes: &'a std::collections::BTreeMap<filament_checked::key::DeclarationKey, Vec<String>>,
    population: &filament_checked::key::DeclarationKey,
    access: &mut Funded<'_, '_>,
) -> Result<Option<&'a Vec<String>>, ModelKeyExpansionError> {
    for (key, keys) in universes {
        access.poll()?;
        if declaration_equal(key, population, access)? {
            return Ok(Some(keys));
        }
    }
    Ok(None)
}
pub(super) fn initial_object<'a>(
    states: &'a [super::super::ModelSimState],
    population: &filament_checked::key::DeclarationKey,
    key: &str,
    access: &mut Funded<'_, '_>,
) -> Result<
    Option<&'a std::sync::Arc<fsl_semantics::model::state::StateObject>>,
    ModelKeyExpansionError,
> {
    for state in states {
        access.poll()?;
        for (candidate, objects) in &state.state().populations {
            access.poll()?;
            if !declaration_equal(candidate, population, access)? {
                continue;
            }
            for (candidate, object) in objects.iter() {
                access.poll()?;
                if access.text_compare(candidate, key)?.is_eq() {
                    return Ok(Some(object));
                }
            }
            break;
        }
    }
    Ok(None)
}
