// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission of selected clock shapes in otherwise data-only records.

use super::{admission_record, bound_refusal, collection_envelope_refusal, AdmissionRecordExt};
use crate::model::observation::{
    AdmissionRecord, ClockSnapshotShape, PathStep, RawForm, RawRecord,
};
use filament_checked::key::DeclarationKey;
use filament_checked::model::timed::{ClockCollectionShape, ClockPlaceStep};
use filament_exact::{
    CardinalityBound, CollectionKind, CollectionType, FieldValue, Integer, Value, ValueType,
};
use fsl_foundation::diagnostic::Code;
use ix_trace_rs::implements;

pub(super) struct Capture<'a> {
    selected: &'a ClockSnapshotShape<'a>,
    member: &'a str,
    slot: ClockCollectionShape,
    elements: Vec<Value>,
}

impl<'a> Capture<'a> {
    pub(super) fn new(selected: &'a ClockSnapshotShape<'a>, root: &str) -> Option<Self> {
        match selected.path {
            [ClockPlaceStep::Field(field), ClockPlaceStep::Slot(outer), ClockPlaceStep::Field(member), ClockPlaceStep::Slot(slot)]
                if field == root && !outer.is_map() && !slot.is_map() =>
            {
                Some(Self {
                    selected,
                    member,
                    slot: *slot,
                    elements: Vec::new(),
                })
            }
            _ => None,
        }
    }

    pub(super) fn member_at(&self, path: &[PathStep]) -> Option<&'a str> {
        matches!(
            path,
            [PathStep::Index(_)] | [PathStep::OptionValue, PathStep::Index(_)]
        )
        .then_some(self.member)
    }

    pub(super) fn align(&mut self, original: &[usize]) {
        self.elements = original
            .iter()
            .map(|index| self.elements[*index].clone())
            .collect();
    }

    #[implements("FR-106-AC-15", "FR-230-AC-67")]
    pub(super) fn record(
        &mut self,
        path: &[PathStep],
        record: RawRecord<'_>,
    ) -> Result<(), AdmissionRecord> {
        let Some(member) = self.member_at(path) else {
            return Ok(());
        };
        let mut member_path = path.to_vec();
        member_path.push(PathStep::Field(member.to_owned()));
        let Some((_, raw)) = record.fields().find(|(field, _)| *field == member) else {
            return Err(
                admission_record(Code::InvalidRuntimeInput, "missing-member")
                    .with("member", member)
                    .with("field", member)
                    .at(member_path),
            );
        };
        let shape = collection(raw.form(), self.slot, self.selected.presence, member_path)
            .map_err(|record| record.with("field", member))?;
        self.elements.push(shape);
        Ok(())
    }

    pub(super) fn finish(self, data: &FieldValue) -> Option<(DeclarationKey, Value)> {
        let element = if self.selected.presence {
            ValueType::collection(CollectionType::new(
                CollectionKind::Sequence,
                ValueType::Boolean,
                None,
            ))
        } else {
            ValueType::Integer
        };
        let value = match data {
            FieldValue::Present(Value::Collection(_)) => filament_exact::from_admitted(
                CollectionType::new(CollectionKind::Sequence, element, None),
                self.elements,
            ),
            FieldValue::Absent => filament_exact::OptionValue::none(element),
            _ => return None,
        };
        Some((self.selected.cell.clone(), value))
    }
}

/// Each completed record owns one occurrence. Sorting the collection moves
/// that occurrence's backing with it, even when two bag members compare equal.
pub(super) fn occurrence_index(value: &Value, input: &[Value]) -> Option<usize> {
    let Value::Composite(record) = value else {
        return None;
    };
    input.iter().position(|candidate| {
        matches!(candidate, Value::Composite(original)
        if std::ptr::eq(&**original, &**record))
    })
}

#[implements("FR-106-AC-84", "FR-230-AC-67")]
fn collection(
    form: RawForm<'_>,
    shape: ClockCollectionShape,
    optional: bool,
    path: Vec<PathStep>,
) -> Result<Value, AdmissionRecord> {
    let kind = match (shape.ordered(), shape.unique()) {
        (true, false) => CollectionKind::Sequence,
        (true, true) => CollectionKind::OrderedSet,
        (false, true) => CollectionKind::Set,
        (false, false) => CollectionKind::Bag,
    };
    if let Some(refusal) = collection_envelope_refusal(form, kind) {
        return Err(refusal.at(path));
    }
    let RawForm::Collection(_, items) = form else {
        return Err(admission_record(Code::InvalidRuntimeInput, "wrong-value-kind").at(path));
    };
    let bound = shape
        .max()
        .and_then(|max| CardinalityBound::new(shape.min(), max).ok());
    let ty = CollectionType::new(kind, ValueType::Boolean, bound);
    let count = items.iter().len();
    if shape.max().is_none() && filament_exact::length_amount(count) < shape.min() {
        return Err(
            admission_record(Code::CardinalityOutOfBound, "below-minimum")
                .with("collection", super::collection_tag(kind))
                .with("count", count.to_string())
                .with("minimum", shape.min().to_string())
                .at(path),
        );
    }
    if let Some(refusal) = bound_refusal(&ty, count) {
        return Err(refusal.at(path));
    }
    let mut bits = Vec::new();
    for (index, item) in items.iter().enumerate() {
        let form = item.form();
        let present = match (optional, form) {
            (true, RawForm::Absent) => false,
            (true, RawForm::Present(clock)) if shell(clock.form()) => true,
            (false, clock) if shell(clock) => true,
            _ => {
                let mut bad = path;
                bad.push(PathStep::Index(index));
                return Err(
                    admission_record(Code::InvalidRuntimeInput, "wrong-value-kind").at(bad),
                );
            }
        };
        if optional {
            bits.push(Value::Boolean(present));
        }
    }
    if optional {
        Ok(filament_exact::from_admitted(ty, bits))
    } else {
        Ok(Value::Integer(Integer::from(count)))
    }
}

fn shell(form: RawForm<'_>) -> bool {
    matches!(form, RawForm::Tuple(tuple)
        if tuple.type_identity() == Some("ix://filament/native/Clock")
            && !tuple.has_extra_member()
            && tuple.components().is_some_and(|components| components.iter().len() == 0))
}
