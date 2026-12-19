// SPDX-License-Identifier: AGPL-3.0-or-later
//! Restore checked clock shapes from the canonical state form.

use super::{
    bad, DeclarationKey, MapType, ModelKeyError, ModelRestoreError, NodeRef, Restore, Value,
    ValueType,
};
use crate::simulation::model::clock_size::{collection_kind, collection_tag};
use filament_checked::model::timed::ClockCollectionShape;
use filament_exact::{CardinalityBound, Integer, IntegerInterval, Outcome, PhysicalStop, Stop};
use fsl_semantics::model::domain_package::{
    DomainPackageRecord, NativeValueType, ScalarValueDomain, ValueTypeRef,
};
use ix_trace_rs::implements;

impl<'s> Restore<'s, '_, '_> {
    #[implements("FR-230-AC-67", "FSpec-FR-181-AC-25")]
    pub(super) fn clock_map(
        &mut self,
        raw: NodeRef<'_>,
        field: &DeclarationKey,
        shape: ClockCollectionShape,
    ) -> Result<Value, ModelRestoreError> {
        let DomainPackageRecord::FieldMember(field) = self.clock_declaration(field)? else {
            return Err(bad());
        };
        let Kind::Map(map) = self.clock_reference_kind(&field.value_type)? else {
            return Err(bad());
        };
        let key_type = match self.clock_reference_kind(&map.keys)? {
            Kind::Value(value_type) => value_type,
            Kind::Map(_) => return Err(bad()),
        };
        let rows = self.map(raw)?;
        let count = u64::try_from(rows.len()).map_err(|_| ModelKeyError::SizeOverflow)?;
        if count < shape.min() || shape.max().is_some_and(|max| count > max) {
            return Err(bad());
        }
        let mut entries = Vec::new();
        for (key, value) in rows {
            self.clock_length(&[value])?;
            let key = self.value(key, &key_type)?;
            self.push(&mut entries, (key, Value::Boolean(true)))?;
        }
        let bound = shape
            .max()
            .and_then(|max| CardinalityBound::new(shape.min(), max).ok());
        let map = MapType::new(key_type, ValueType::Boolean, bound).map_err(|_| bad())?;
        filament_exact::from_admitted_map(map, entries, self.budget.bounds(), self.budget.storage())
            .map_err(stopped)
    }

    fn clock_declaration(
        &mut self,
        key: &DeclarationKey,
    ) -> Result<&'s DomainPackageRecord, ModelRestoreError> {
        let system = self.system;
        for view in &system.model.views {
            for record in &view.view.domain_package().records {
                self.tick(1)?;
                if record.key() == key {
                    return Ok(record);
                }
            }
        }
        Err(bad())
    }

    fn clock_reference_kind(
        &mut self,
        mut value: &'s ValueTypeRef,
    ) -> Result<Kind<'s>, ModelRestoreError> {
        let mut aliases = Vec::new();
        loop {
            match value {
                ValueTypeRef::Resolved(value) => return Ok(Kind::Value((**value).clone())),
                ValueTypeRef::Native(native) => {
                    return native_type(*native).map(Kind::Value).ok_or_else(bad)
                }
                ValueTypeRef::Package(key) => {
                    self.tick(aliases.len())?;
                    if aliases.contains(&key) {
                        return Err(bad());
                    }
                    self.push(&mut aliases, key)?;
                    match self.clock_declaration(key)? {
                        DomainPackageRecord::MapType(map) => return Ok(Kind::Map(map)),
                        DomainPackageRecord::AliasType(alias) => value = &alias.target,
                        DomainPackageRecord::ScalarType(scalar) => {
                            return scalar_type(&scalar.domain).map(Kind::Value).ok_or_else(bad);
                        }
                        _ => return Err(bad()),
                    }
                }
                _ => return Err(bad()),
            }
        }
    }
}

enum Kind<'a> {
    Map(&'a fsl_semantics::model::domain_package::MapTypeRecord),
    Value(ValueType),
}

fn native_type(native: NativeValueType) -> Option<ValueType> {
    match native {
        NativeValueType::Boolean => Some(ValueType::Boolean),
        NativeValueType::Integer => Some(ValueType::Integer),
        NativeValueType::Text | NativeValueType::String => Some(ValueType::String),
        NativeValueType::Uuid => Some(ValueType::Uuid),
        NativeValueType::Timestamp => Some(ValueType::Timestamp),
        NativeValueType::Bytes => Some(ValueType::Bytes),
        _ => None,
    }
}

fn scalar_type(domain: &ScalarValueDomain) -> Option<ValueType> {
    match domain {
        ScalarValueDomain::Integer { lower, upper } => {
            IntegerInterval::new(Integer::from(*lower), Integer::from(*upper))
                .ok()
                .map(ValueType::Int)
        }
        ScalarValueDomain::Text(text) => Some(ValueType::Text(*text)),
        ScalarValueDomain::Decimal(decimal) => Some(ValueType::Decimal(decimal.clone())),
        ScalarValueDomain::Rational {
            domain: Some(domain),
            unit: None,
        } => Some(ValueType::Rational(domain.clone())),
        ScalarValueDomain::Native(native) => native_type(*native),
        _ => None,
    }
}

/// A kernel stop as the restoration's refusal: a construction refusal is a
/// malformed key, cancellation keeps its observed cause, and every other stop
/// is carried unchanged.
fn stopped(stop: Stop) -> ModelRestoreError {
    match stop {
        Stop::Semantic(_) => bad(),
        Stop::Cancelled { cause } => ModelKeyError::Cancelled(cause).into(),
        Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => {
            ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: requested_bytes,
            })
            .into()
        }
        other => ModelRestoreError::Stopped(Box::new(other)),
    }
}

/// The value of a completed kernel construction.
fn finished<T>(outcome: Outcome<T>) -> Result<T, ModelRestoreError> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stopped(stop)),
    }
}

impl Restore<'_, '_, '_> {
    #[implements("FR-230-AC-67", "FSpec-FR-181-AC-25")]
    pub(super) fn clock_sized_records(
        &mut self,
        owner: &DeclarationKey,
        field: &super::super::StateField,
        raw: NodeRef<'_>,
        cells: &mut std::collections::BTreeMap<DeclarationKey, Value>,
    ) -> Result<Option<Value>, ModelRestoreError> {
        use super::{member, tagged, text, CompositeShape, FieldValue, Node, Presence};
        use filament_checked::model::timed::ClockPlaceStep;
        use filament_exact::{CollectionKind, CollectionType};
        let system = self.system;
        let mut shapes = Vec::new();
        for selected in &system.clock_size_places {
            self.tick(1)?;
            if selected.needs_snapshot_shape()
                && selected.field.field() == &field.key
                && system.model.type_identity(owner).is_some_and(|owner| {
                    system.types.conforms(owner, selected.field.owner().clone())
                })
            {
                self.push(&mut shapes, (selected, Vec::new()))?;
            }
        }
        if shapes.is_empty() {
            return Ok(None);
        }
        let ValueType::Collection(collection) = &field.value_type else {
            return Err(bad());
        };
        let ValueType::Composite(expected) = collection.element() else {
            return Err(bad());
        };
        tagged(raw, collection_tag(collection.kind()))?;
        let mut data = Vec::new();
        for item in self.array(member(raw, "elements")?)? {
            tagged(item, "record")?;
            let name = text(member(item, "name")?)?;
            let own = system
                .types
                .composites()
                .find(|candidate| {
                    super::super::encode::node_declaration_text(&candidate.key()).as_deref()
                        == Some(name)
                })
                .ok_or_else(bad)?;
            if !system.types.composite_conforms(own.key(), expected.clone()) {
                return Err(bad());
            }
            let CompositeShape::Record(fields) = own.shape() else {
                return Err(bad());
            };
            let rows = self.array(member(item, "fields")?)?;
            if rows.len() != fields.len() + shapes.len() {
                return Err(bad());
            }
            let mut values = Vec::new();
            for declared in fields {
                self.tick(rows.len())?;
                let raw = field_value(&rows, declared.name())?;
                let value = if matches!(raw.node(), Node::Null)
                    && declared.presence() == Presence::Optional
                {
                    FieldValue::Absent
                } else {
                    FieldValue::Present(self.value(raw, declared.value_type())?)
                };
                self.push(&mut values, value)?;
            }
            for (selected, values) in &mut shapes {
                let [_, _, ClockPlaceStep::Field(name), ClockPlaceStep::Slot(slot)] =
                    selected.field.path()
                else {
                    return Err(bad());
                };
                self.tick(rows.len())?;
                let raw = field_value(&rows, name)?;
                let kind = collection_kind(*slot);
                tagged(raw, collection_tag(kind))?;
                let clocks = self.array(member(raw, "elements")?)?;
                let length =
                    u64::try_from(clocks.len()).map_err(|_| ModelKeyError::SizeOverflow)?;
                if length < (*slot).min() || (*slot).max().is_some_and(|max| length > max) {
                    return Err(bad());
                }
                let value = if selected.field.presence_bit() {
                    let mut bits = Vec::new();
                    for clock in clocks {
                        let bit = self.clock_bit(clock)?;
                        self.push(&mut bits, bit)?;
                    }
                    self.shape_collection(kind, ValueType::Boolean, bits)?
                } else {
                    self.clock_length(&clocks)?
                };
                self.push(values, value)?;
            }
            let record = finished(filament_exact::from_admitted_slots(
                own.key(),
                values.into_boxed_slice(),
                self.budget.bounds(),
                self.budget.storage(),
            ))?;
            self.push(&mut data, record)?;
        }
        let mut original = Vec::new();
        if !collection.kind().is_ordered() {
            for record in &data {
                self.tick(1)?;
                let copy = record
                    .checked_copy(self.budget.bounds(), self.budget.storage())
                    .map_err(stopped)?;
                self.push(&mut original, copy)?;
            }
        }
        let formed = if collection.kind() == CollectionKind::Bag {
            finished(filament_exact::form_grouped(
                collection,
                data,
                self.budget.bounds(),
                self.budget.storage(),
            ))?
        } else {
            finished(filament_exact::form(
                collection,
                data,
                self.budget.bounds(),
                self.budget.storage(),
            ))?
        };
        let Value::Collection(records) = &formed else {
            return Err(bad());
        };
        let mut permutation = Vec::new();
        if !collection.kind().is_ordered() {
            if records.elements().len() != original.len() {
                return Err(bad());
            }
            for record in records.elements() {
                let Value::Composite(record) = record else {
                    return Err(bad());
                };
                self.tick(original.len())?;
                let index = original
                    .iter()
                    .position(|candidate| {
                        matches!(candidate,
                    Value::Composite(candidate) if std::ptr::eq(&**candidate, &**record))
                    })
                    .ok_or_else(bad)?;
                self.push(&mut permutation, index)?;
            }
        }
        for (selected, mut values) in shapes {
            if values.len() != records.elements().len() {
                return Err(bad());
            }
            let element = if selected.field.presence_bit() {
                let [_, _, _, ClockPlaceStep::Slot(slot)] = selected.field.path() else {
                    return Err(bad());
                };
                ValueType::collection(CollectionType::new(
                    collection_kind(*slot),
                    ValueType::Boolean,
                    None,
                ))
            } else {
                ValueType::Integer
            };
            if !permutation.is_empty() {
                let mut ordered = Vec::new();
                for source in &permutation {
                    let value = std::mem::replace(&mut values[*source], Value::Boolean(false));
                    self.push(&mut ordered, value)?;
                }
                values = ordered;
            }
            let shape = self.shape_collection(CollectionKind::Sequence, element, values)?;
            self.retain(
                std::mem::size_of::<(DeclarationKey, Value)>() * 4
                    + selected.cell.package.len()
                    + selected.cell.node.len(),
            )?;
            cells.insert(selected.cell.clone(), shape);
        }
        Ok(Some(formed))
    }

    fn shape_collection(
        &mut self,
        kind: filament_exact::CollectionKind,
        element: ValueType,
        values: Vec<Value>,
    ) -> Result<Value, ModelRestoreError> {
        let ty = filament_exact::CollectionType::new(kind, element, None);
        finished(filament_exact::form_collection(
            &ty,
            values,
            self.budget.bounds(),
            self.budget.storage(),
        ))
    }
}

fn field_value<'a>(rows: &[NodeRef<'a>], name: &str) -> Result<NodeRef<'a>, ModelRestoreError> {
    use super::{member, text};
    let row = rows
        .iter()
        .find(|row| member(**row, "name").and_then(text).ok() == Some(name))
        .ok_or_else(bad)?;
    member(*row, "value")
}
