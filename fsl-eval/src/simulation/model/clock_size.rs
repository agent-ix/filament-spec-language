// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clock collection shape reads from original timed states.

use super::key_budget::{reserve, KeyPolicy};
use super::walk::stop;
use super::ModelKeyError;
use super::{DeclarationKey, ModelCheckInput, ModelSystem, BROKEN};
use crate::context::EvalContext;
use crate::simulation::ExpansionFailure;
use filament_checked::model::timed::{CheckedClockField, ClockCollectionShape, ClockPlaceStep};
use filament_exact::{CollectionKind, NodeKey, Outcome, Stop, Value};
use fsl_semantics::model::object_environment::{
    ClockSizeObservation, ClockSizeShape, ClockSlotKey, ClockSlotObservation,
};
use fsl_semantics::model::state::{ModelState, StateObject};
use ix_trace_rs::implements;
use std::sync::Arc;

pub(super) const SHAPE_CELL_PACKAGE: &str = "\0clock-size";

pub(super) fn collection_kind(shape: ClockCollectionShape) -> CollectionKind {
    match (shape.ordered(), shape.unique()) {
        (true, false) => CollectionKind::Sequence,
        (true, true) => CollectionKind::OrderedSet,
        (false, true) => CollectionKind::Set,
        (false, false) => CollectionKind::Bag,
    }
}

pub(super) fn collection_tag(kind: CollectionKind) -> &'static str {
    match kind {
        CollectionKind::Sequence => "sequence",
        CollectionKind::Set => "set",
        CollectionKind::Bag => "bag",
        CollectionKind::OrderedSet => "ordered-set",
    }
}

#[derive(Clone)]
pub(super) struct SelectedPlace<'a> {
    pub(super) key: &'a NodeKey,
    pub(super) field: &'a CheckedClockField,
    pub(super) cell: DeclarationKey,
}

impl SelectedPlace<'_> {
    pub(super) fn needs_snapshot_shape(&self) -> bool {
        matches!(self.field.path(), [ClockPlaceStep::Field(_), ClockPlaceStep::Slot(outer), ClockPlaceStep::Field(_), ClockPlaceStep::Slot(inner)] if !outer.is_map() && !inner.is_map())
    }

    pub(super) fn needs_snapshot_map(&self) -> bool {
        matches!(self.field.path(), [ClockPlaceStep::Field(_), ClockPlaceStep::Slot(slot)] if slot.is_map())
    }
}

pub(super) fn selected_map(places: &[SelectedPlace<'_>], field: &DeclarationKey) -> bool {
    places
        .iter()
        .any(|place| place.needs_snapshot_map() && place.field.field() == field)
}

#[implements("FR-230-AC-67", "FSpec-FR-772-AC-4")]
pub(super) fn selected_places<'a>(input: &ModelCheckInput<'a>) -> Vec<SelectedPlace<'a>> {
    let mut selected: Vec<SelectedPlace<'a>> = Vec::new();
    for key in input.clock_size_places() {
        if selected.iter().any(|place| place.key == key) {
            continue;
        }
        let Some(field) = input.timed_models.iter().find_map(|model| {
            model
                .place_nodes()
                .iter()
                .zip(model.clocks())
                .find_map(|(held, field)| (held == key).then_some(field))
        }) else {
            // This input does not retain every selected timed source.
            continue;
        };
        let cell = if matches!(
            field.path(),
            [ClockPlaceStep::Field(_), ClockPlaceStep::Slot(_)]
                | [
                    ClockPlaceStep::Field(_),
                    ClockPlaceStep::Slot(_),
                    ClockPlaceStep::Slot(_)
                ]
        ) {
            field.field().clone()
        } else {
            // This internal label lies outside the model identity grammar.
            DeclarationKey {
                package: SHAPE_CELL_PACKAGE.to_owned(),
                node: selected.len().to_string(),
            }
        };
        selected.push(SelectedPlace { key, field, cell });
    }
    selected
}

impl ModelSystem<'_> {
    #[implements("FR-230-AC-67", "FSpec-FR-772-AC-4")]
    pub(super) fn clock_size_observations(
        &self,
        state: &ModelState,
        slot_rows: usize,
        policy: &dyn KeyPolicy,
    ) -> Result<Option<Arc<Vec<ClockSizeObservation>>>, ExpansionFailure> {
        if self.clock_size_places.is_empty() {
            return Ok(None);
        }
        let mut rows = Vec::new();
        for selected in &self.clock_size_places {
            for objects in state.populations.values() {
                for (name, stored) in objects.iter() {
                    policy.poll()?;
                    let Some(value) = stored.fields.get(&selected.cell) else {
                        continue;
                    };
                    let Some((owner, _)) = self.model.reference_components(&stored.type_identity)
                    else {
                        continue;
                    };
                    if !self
                        .types
                        .conforms(
                            owner,
                            selected.field.owner(),
                            policy.bounds(),
                            policy.storage(),
                        )
                        .map_err(|stop| key_stop(policy, stop))?
                    {
                        continue;
                    }
                    let shape = observed(
                        value,
                        selected.field.path(),
                        selected.field.presence_bit(),
                        policy,
                    )?;
                    let owner = self
                        .model
                        .object_reference(
                            &stored.type_identity,
                            name,
                            policy.bounds(),
                            policy.storage(),
                        )
                        .map_err(|failure| match failure {
                            fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                                policy.fail(ModelKeyError::from(stop))
                            }
                            fsl_semantics::model::observation::AdmissionFailure::Recorded(
                                record,
                            ) => policy.fail(ModelKeyError::Stopped(record)),
                            _ => stop(BROKEN),
                        })?;
                    reserve(Some(policy), &mut rows, 1)?;
                    rows.push(ClockSizeObservation {
                        place: selected.key.clone(),
                        owner,
                        shape,
                    });
                }
            }
        }
        if rows.is_empty() {
            return Ok(None);
        }
        super::timed::local_admission::map_entry::<ClockSlotKey, ClockSlotObservation>(
            Some(policy),
            slot_rows,
        )?;
        policy.admit(
            std::mem::size_of::<Vec<ClockSizeObservation>>() + 2 * std::mem::size_of::<usize>(),
        )?;
        Ok(Some(Arc::new(rows)))
    }
}

#[implements("FR-230-AC-67", "FSpec-FR-772-AC-4")]
fn observed(
    value: &Value,
    path: &[ClockPlaceStep],
    presence: bool,
    policy: &dyn KeyPolicy,
) -> Result<ClockSizeShape, ExpansionFailure> {
    if matches!(value, Value::Option(option) if option.payload().is_none()) {
        return Ok(ClockSizeShape::Absent);
    }
    let (slot, rest) = first_slot(path, policy)?.ok_or_else(|| stop(BROKEN))?;
    if first_slot(rest, policy)?.is_some() {
        return match value {
            Value::Collection(values) if !slot.is_map() => {
                let mut elements = Vec::new();
                reserve(Some(policy), &mut elements, values.elements().len())?;
                for value in values.elements() {
                    elements.push(observed(value, rest, presence, policy)?);
                }
                Ok(ClockSizeShape::Positions(elements))
            }
            Value::Map(values) if slot.is_map() => {
                let mut entries = Vec::new();
                reserve(Some(policy), &mut entries, values.entries().len())?;
                for (key, value) in values.entries() {
                    entries.push((
                        policy.copy_value(key)?,
                        observed(value, rest, presence, policy)?,
                    ));
                }
                Ok(ClockSizeShape::Entries(entries))
            }
            _ => Err(stop(BROKEN)),
        };
    }
    match value {
        Value::Integer(count) if !slot.is_map() && !presence => {
            policy.poll()?;
            let count = count.to_u64().ok_or_else(|| stop(BROKEN))?;
            Ok(ClockSizeShape::Count(count))
        }
        Value::Collection(values) if !slot.is_map() && presence => {
            let mut elements = Vec::new();
            reserve(Some(policy), &mut elements, values.elements().len())?;
            for element in values.elements() {
                policy.poll()?;
                let Value::Boolean(present) = element else {
                    return Err(stop(BROKEN));
                };
                elements.push(*present);
            }
            Ok(ClockSizeShape::OptionalSlots(elements))
        }
        Value::Map(values) if slot.is_map() => {
            let mut keys = Vec::new();
            reserve(Some(policy), &mut keys, values.entries().len())?;
            for (key, _) in values.entries() {
                keys.push(policy.copy_value(key)?);
            }
            Ok(ClockSizeShape::MapKeys(keys))
        }
        _ => Err(stop(BROKEN)),
    }
}

fn first_slot<'a>(
    mut path: &'a [ClockPlaceStep],
    policy: &dyn KeyPolicy,
) -> Result<Option<(&'a ClockCollectionShape, &'a [ClockPlaceStep])>, ExpansionFailure> {
    while let Some((step, rest)) = path.split_first() {
        policy.poll()?;
        if let ClockPlaceStep::Slot(slot) = step {
            return Ok(Some((slot, rest)));
        }
        path = rest;
    }
    Ok(None)
}

impl ModelSystem<'_> {
    pub(super) fn writes_clock_size_shape(&self, field: &super::StateField) -> bool {
        self.clock_size_places
            .iter()
            .any(|selected| selected.needs_snapshot_shape() && selected.field.field() == &field.key)
    }

    #[implements("FR-226-AC-13", "FR-230-AC-67", "FSpec-FR-181-AC-25")]
    pub(super) fn carry_clock_size_shapes(
        &self,
        field: &super::StateField,
        before: &StateObject,
        after: &mut StateObject,
        provenance: &[crate::value::Provenance],
        policy: Option<&dyn KeyPolicy>,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let Some(policy) = policy else {
            return super::timed::initial_nested::funded(ctx, |policy| {
                self.carry_clock_size_shapes(field, before, after, provenance, Some(policy), ctx)
            });
        };
        for selected in &self.clock_size_places {
            policy.poll()?;
            if selected.field.field() != &field.key || !selected.needs_snapshot_shape() {
                continue;
            }
            let Some(Value::Collection(previous)) = before.fields.get(&selected.cell).map(|v| &**v)
            else {
                continue;
            };
            let missing = || {
                stop(filament_semantic_value::catalog::CatalogCode::new(
                    "invalid_runtime_input",
                    "missing-member",
                ))
            };
            let mut shapes = Vec::new();
            reserve(Some(policy), &mut shapes, provenance.len())?;
            for origin in provenance {
                policy.poll()?;
                let crate::value::Provenance::Carried {
                    field: original,
                    slot,
                } = origin
                else {
                    return Err(missing());
                };
                let previous = if original == &field.name {
                    previous
                } else {
                    let mut original_shape = None;
                    for from in &self.clock_size_places {
                        policy.poll()?;
                        if matches!(from.field.path().first(), Some(ClockPlaceStep::Field(name)) if name == original)
                            && from.field.path().get(1..) == selected.field.path().get(1..)
                            && from.field.owner() == selected.field.owner()
                        {
                            if let Some(Value::Collection(rows)) =
                                before.fields.get(&from.cell).map(|v| &**v)
                            {
                                original_shape = Some(rows);
                                break;
                            }
                        }
                    }
                    original_shape.ok_or_else(missing)?
                };
                let shape = previous.elements().get(*slot).ok_or_else(missing)?;
                shapes.push(
                    shape
                        .checked_copy(ctx.bounds())
                        .map_err(|stop| key_stop(policy, stop))?,
                );
            }
            let target = after.fields.get_mut(&selected.cell).ok_or_else(missing)?;
            let formed = filament_exact::form_collection(
                previous.collection_type(),
                shapes,
                ctx.bounds(),
                ctx.builder(),
            );
            let shape = match formed {
                Outcome::Completed(shape) => shape,
                Outcome::Stopped(stop) => return Err(key_stop(policy, stop)),
            };
            *target = filament_exact::StorageBox::admitted(shape, ctx.bounds(), ctx.builder())
                .map_err(|stop| key_stop(policy, stop))?;
        }
        Ok(())
    }
}

impl ModelSystem<'_> {
    #[implements("FR-230-AC-78", "FSpec-FR-415-AC-13")]
    pub(super) fn selected_clock_map<'a>(
        &self,
        field: &CheckedClockField,
        object: &'a StateObject,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<Option<&'a filament_exact::MapValue>, ExpansionFailure> {
        for selected in &self.clock_size_places {
            work(policy)?;
            if std::ptr::eq(selected.field, field) && selected.needs_snapshot_map() {
                return match object.fields.get(&selected.cell).map(|v| &**v) {
                    Some(Value::Map(map)) => Ok(Some(map)),
                    None => Ok(None),
                    _ => Err(stop(BROKEN)),
                };
            }
        }
        Ok(None)
    }

    #[implements("FR-230-AC-67", "FR-230-AC-78")]
    pub(super) fn selected_record_clock_shape<'a>(
        &self,
        field: &CheckedClockField,
        object: &'a StateObject,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<Option<&'a Value>, ExpansionFailure> {
        for selected in &self.clock_size_places {
            work(policy)?;
            if std::ptr::eq(selected.field, field) && selected.needs_snapshot_shape() {
                return Ok(object.fields.get(&selected.cell).map(|v| &**v));
            }
        }
        Ok(None)
    }
}

/// A kernel stop as the key policy's stop, carried as it arose.
fn key_stop(policy: &dyn KeyPolicy, stop: Stop) -> ExpansionFailure {
    policy.fail(ModelKeyError::from(stop))
}

fn work(policy: Option<&dyn KeyPolicy>) -> Result<(), ExpansionFailure> {
    policy.map_or(Ok(()), |policy| policy.poll())
}

fn rows(shape: &Value) -> Option<&[Value]> {
    let Value::Collection(rows) = shape else {
        return None;
    };
    Some(rows.elements())
}

pub(super) fn record_clock_shape_at(shape: &Value, outer: usize) -> Option<&Value> {
    rows(shape)?.get(outer)
}

fn inner_count(
    count: &filament_exact::Integer,
    policy: Option<&dyn KeyPolicy>,
) -> Result<u64, ExpansionFailure> {
    if let Some(policy) = policy {
        policy.poll()?;
    }
    count.to_u64().ok_or_else(|| stop(BROKEN))
}

pub(super) fn held_clock_count(
    shape: &Value,
    policy: Option<&dyn KeyPolicy>,
) -> Result<u64, ExpansionFailure> {
    let mut total = 0_u64;
    for row in rows(shape).into_iter().flatten() {
        work(policy)?;
        match row {
            Value::Integer(count) => total = total.saturating_add(inner_count(count, policy)?),
            Value::Collection(bits) => {
                for bit in bits.elements() {
                    work(policy)?;
                    total = total.saturating_add(u64::from(matches!(bit, Value::Boolean(true))));
                }
            }
            _ => return Err(stop(BROKEN)),
        }
    }
    Ok(total)
}

pub(super) fn held_clock_at(
    shape: &Value,
    slots: &[usize],
    policy: Option<&dyn KeyPolicy>,
) -> Result<bool, ExpansionFailure> {
    work(policy)?;
    let [outer, inner] = slots else {
        return Err(stop(BROKEN));
    };
    match rows(shape).and_then(|rows| rows.get(*outer)) {
        Some(Value::Integer(count)) => {
            let inner = u64::try_from(*inner).map_err(|_| stop(BROKEN))?;
            Ok(inner < inner_count(count, policy)?)
        }
        Some(Value::Collection(bits)) => Ok(matches!(
            bits.elements().get(*inner),
            Some(Value::Boolean(true))
        )),
        None => Ok(false),
        _ => Err(stop(BROKEN)),
    }
}

pub(super) fn held_clock_slots(
    shape: &Value,
    policy: Option<&dyn KeyPolicy>,
    mut receive: impl FnMut(&[usize]) -> Result<bool, ExpansionFailure>,
) -> Result<(), ExpansionFailure> {
    for (outer, row) in rows(shape).into_iter().flatten().enumerate() {
        work(policy)?;
        match row {
            Value::Integer(count) => {
                let count =
                    usize::try_from(inner_count(count, policy)?).map_err(|_| stop(BROKEN))?;
                for inner in 0..count {
                    work(policy)?;
                    if !receive(&[outer, inner])? {
                        return Ok(());
                    }
                }
            }
            Value::Collection(bits) => {
                for (inner, bit) in bits.elements().iter().enumerate() {
                    work(policy)?;
                    if matches!(bit, Value::Boolean(true)) && !receive(&[outer, inner])? {
                        return Ok(());
                    }
                }
            }
            _ => return Err(stop(BROKEN)),
        }
    }
    Ok(())
}
