// SPDX-License-Identifier: AGPL-3.0-or-later
//! Indexed record candidates and direct-field cost order for value synthesis.

use super::{
    count, product_digits_selected, record_orders, synthesis_text, unrank, Counted, Domain, Ranked,
    Space, TextCache,
};
use filament_exact::{
    from_admitted_slots, Charge, ChargePoint, FieldValue, Incomplete, Integer, Meter, NodeKey,
    Value, ValueType,
};
use filament_semantic_value::declaration::{CompositeShape, FieldDeclaration, TypeEnvironment};
use ix_trace_rs::implements;
use std::collections::BTreeMap;

/// Finite value-synthesis record with a known cardinality.
pub struct FiniteRecordDomain {
    domain: Domain,
    order: Vec<usize>,
    radices: Vec<u128>,
    count: u128,
    objective_slot: Option<usize>,
    descending_upper: Option<Integer>,
    materialization_work: Integer,
    text_cache: TextCache,
}

impl FiniteRecordDomain {
    /// Number of candidates, saturated above any synthesis candidate limit.
    pub fn count(&self) -> u128 {
        self.count
    }

    /// Materialize a candidate and its direct objective. A missing candidate
    /// below the count is a construction failure.
    pub fn candidate(
        &mut self,
        index: u128,
        meter: &mut Meter,
    ) -> Result<Option<(Value, Option<Integer>)>, Incomplete> {
        charge_record_work(meter, self.materialization_work.clone())?;
        let Domain::Space(space) = &self.domain else {
            return Ok(None);
        };
        let Space::Composite {
            declaration,
            fields,
            ..
        } = space.as_ref()
        else {
            return Ok(None);
        };
        let Some(digits) = product_digits_selected(index, self.radices.iter().copied(), &mut None)
        else {
            return Ok(None);
        };
        let mut values: Vec<_> = std::iter::repeat_with(|| FieldValue::Absent)
            .take(fields.len())
            .collect();
        let mut key = None;
        for (&slot, digit) in self.order.iter().zip(digits) {
            let (optional, field) = &fields[slot];
            let Some(rank) = digit.checked_sub(u128::from(*optional)) else {
                continue;
            };
            let value = match (
                self.objective_slot == Some(slot),
                &self.descending_upper,
                field,
            ) {
                (true, Some(upper), _) => u64::try_from(rank)
                    .ok()
                    .map(|offset| Value::Integer(upper.sub(&Integer::from(offset)))),
                (_, _, Space::Plain(Domain::Text(text)))
                    if synthesis_text::supports(text.profile()) =>
                {
                    synthesis_text::candidate(text, rank, meter)?
                }
                _ => unrank(Ranked::Space(field, rank), &mut self.text_cache),
            };
            let Some(value) = value else {
                return Ok(None);
            };
            if self.objective_slot == Some(slot) {
                let Value::Integer(objective) = &value else {
                    return Ok(None);
                };
                key = Some(objective.clone());
            }
            values[slot] = FieldValue::Present(value);
        }
        Ok(Some((
            from_admitted_slots(declaration.clone(), values.into_boxed_slice()),
            key,
        )))
    }
}

fn charge_record_work(meter: &mut Meter, work: Integer) -> Result<(), Incomplete> {
    meter.charge(Charge::new(ChargePoint::ModelCandidate).work(work))
}

/// Prepare a finite record of bounded integer, Boolean, enum or bounded Text
/// fields. `declared` supplies field order for records whose slots use key
/// order. A direct objective names a required integer field and direction.
#[implements("FSpec-FR-194-AC-4")]
pub fn finite_record_domain(
    value_type: &ValueType,
    types: &TypeEnvironment,
    declared: &BTreeMap<NodeKey, Vec<String>>,
    objective: Option<(&str, bool)>,
    meter: &mut Meter,
) -> Result<Option<FiniteRecordDomain>, Incomplete> {
    let ValueType::Composite(key) = value_type else {
        return Ok(None);
    };
    let Some(CompositeShape::Record(fields)) = types.composite(key.clone()).map(|row| row.shape())
    else {
        return Ok(None);
    };
    let field_work = filament_exact::length_amount(fields.len()).saturating_add(1);
    let mut materialization_work = Integer::from(field_work);
    charge_record_work(meter, materialization_work.clone())?;
    for field in fields {
        if let ValueType::Text(text) = field.value_type() {
            if !synthesis_text::supports(text.profile()) {
                // The normalization backend builds suffix tables through the
                // authored bound. Admit that preparation before allocation.
                let lengths = Integer::from(text.max()).add(&Integer::one());
                let work = lengths.mul(&lengths).mul(&Integer::from(256_u64));
                charge_record_work(meter, work.clone())?;
                materialization_work = materialization_work.add(&work);
            }
        }
    }
    Ok(prepare_record_domain(
        value_type,
        types,
        declared,
        objective,
        fields,
        materialization_work,
    ))
}

fn prepare_record_domain(
    value_type: &ValueType,
    types: &TypeEnvironment,
    declared: &BTreeMap<NodeKey, Vec<String>>,
    objective: Option<(&str, bool)>,
    fields: &[FieldDeclaration],
    materialization_work: Integer,
) -> Option<FiniteRecordDomain> {
    if fields.iter().any(|field| {
        !matches!(
            field.value_type(),
            ValueType::Boolean | ValueType::Int(_) | ValueType::Enum(_) | ValueType::Text(_)
        )
    }) {
        return None;
    }
    let domain = Domain::of(value_type, &[], types, &record_orders(types, declared))?;
    let Domain::Space(space) = &domain else {
        return None;
    };
    let Space::Composite {
        fields: slots,
        order,
        ..
    } = space.as_ref()
    else {
        return None;
    };
    let mut order = order.clone();
    let (objective_slot, descending_upper) = if let Some((name, descending)) = objective {
        let slot = fields.iter().position(|field| field.name() == name)?;
        let ValueType::Int(interval) = fields[slot].value_type() else {
            return None;
        };
        if slots.get(slot)?.0 {
            return None;
        }
        let position = order.iter().position(|index| *index == slot)?;
        order[..=position].rotate_right(1);
        (Some(slot), descending.then(|| interval.upper().clone()))
    } else {
        (None, None)
    };
    let mut text_cache = TextCache::default();
    let radices: Vec<_> = order
        .iter()
        .map(|slot| {
            let (optional, field) = &slots[*slot];
            let count = match field {
                Space::Plain(Domain::Text(text)) => synthesis_text::cardinality(text)
                    .unwrap_or_else(|| count(Counted::Space(field), &mut text_cache)),
                _ => count(Counted::Space(field), &mut text_cache),
            };
            count.saturating_add(u128::from(*optional))
        })
        .collect();
    let count = radices.iter().copied().fold(1_u128, u128::saturating_mul);
    Some(FiniteRecordDomain {
        domain,
        order,
        radices,
        count,
        objective_slot,
        descending_upper,
        materialization_work,
        text_cache,
    })
}
