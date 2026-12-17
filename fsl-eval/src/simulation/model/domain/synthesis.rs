// SPDX-License-Identifier: AGPL-3.0-or-later
//! Indexed record candidates and direct-field cost order for value synthesis.

use super::{record_orders, Domain, Space, TextCache};
use filament_exact::{FieldValue, Integer, NodeKey, TextType, Value, ValueType};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use ix_trace_rs::implements;
use std::collections::BTreeMap;

/// Finite value-synthesis record with a known cardinality.
pub struct FiniteRecordDomain {
    domain: Domain,
    count: u128,
    objective_slot: Option<usize>,
    materialization_work: Integer,
    text_cache: TextCache,
}

impl FiniteRecordDomain {
    /// Number of candidates, saturated above any synthesis candidate limit.
    pub fn count(&self) -> u128 {
        self.count
    }

    /// Materialize a candidate and its direct objective. A missing candidate
    /// below `count()` is a construction failure.
    pub fn candidate(
        &mut self,
        index: u128,
        meter: &mut filament_exact::Meter,
    ) -> Result<Option<(Value, Option<Integer>)>, filament_exact::Incomplete> {
        charge_record_work(meter, self.materialization_work.clone())?;
        Ok(self.materialize(index))
    }

    fn materialize(&mut self, index: u128) -> Option<(Value, Option<Integer>)> {
        let value = self.domain.nth_with_cache(index, &mut self.text_cache)?;
        let objective = match self.objective_slot {
            Some(slot) => {
                let Value::Composite(record) = &value else {
                    return None;
                };
                let FieldValue::Present(Value::Integer(key)) = record.slots().get(slot)? else {
                    return None;
                };
                Some(key.clone())
            }
            None => None,
        };
        Some((value, objective))
    }
}

fn charge_record_work(
    meter: &mut filament_exact::Meter,
    work: Integer,
) -> Result<(), filament_exact::Incomplete> {
    meter
        .charge(filament_exact::Charge::new(filament_exact::ChargePoint::ModelCandidate).work(work))
}

/// Prepare a finite record of bounded integer, Boolean, enum or bounded Text
/// fields.
/// `declared` supplies field order for records whose runtime slots use key order.
/// A direct objective names a required integer field and whether to descend.
#[implements("FSpec-FR-194-AC-4")]
pub fn finite_record_domain(
    value_type: &ValueType,
    types: &TypeEnvironment,
    declared: &BTreeMap<NodeKey, Vec<String>>,
    objective: Option<(&str, bool)>,
    meter: &mut filament_exact::Meter,
) -> Result<Option<FiniteRecordDomain>, filament_exact::Incomplete> {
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
            let needed = Integer::from(synthesis_text_max(text)).add(&Integer::one());
            // Length counts and their intermediate integers grow with the
            // length bound. Admit the table work before its construction.
            let work = needed.mul(&needed).mul(&Integer::from(4_u64));
            materialization_work = materialization_work.add(&work);
            meter.charge(
                filament_exact::Charge::new(filament_exact::ChargePoint::TextInputBytes)
                    .work(work)
                    .exact_size(
                        filament_exact::LimitKind::TextInputBytes,
                        needed.mul(&Integer::from(4_u64)),
                    ),
            )?;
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

/// Every retained lowercase ASCII string is admitted in all text profiles.
/// The 26^14 strings of length 14 already cover every u64 search index.
/// The enumerator visits lengths in ascending order.
fn synthesis_text_max(text: &TextType) -> u64 {
    text.max().min(text.min().max(14))
}

fn prepare_record_domain(
    value_type: &ValueType,
    types: &TypeEnvironment,
    declared: &BTreeMap<NodeKey, Vec<String>>,
    objective: Option<(&str, bool)>,
    fields: &[filament_semantic_value::declaration::FieldDeclaration],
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
    let mut domain = Domain::of(value_type, &[], types, &record_orders(types, declared))?;
    let Domain::Space(space) = &mut domain else {
        return None;
    };
    let Space::Composite {
        fields: slots,
        order,
        ..
    } = space.as_mut()
    else {
        return None;
    };
    for (_, field) in slots.iter_mut() {
        if let Space::Plain(Domain::Text {
            declared,
            enumeration,
        }) = field
        {
            *enumeration = TextType::new(
                declared.min(),
                synthesis_text_max(declared),
                declared.profile(),
            )
            .ok()?;
        }
    }
    let objective_slot = if let Some((name, descending)) = objective {
        let slot = fields.iter().position(|field| field.name() == name)?;
        let ValueType::Int(interval) = fields[slot].value_type() else {
            return None;
        };
        let (
            false,
            Space::Plain(Domain::Int {
                first,
                descending: reverse,
                ..
            }),
        ) = slots.get_mut(slot)?
        else {
            return None;
        };
        let position = order.iter().position(|index| *index == slot)?;
        order[..=position].rotate_right(1);
        if descending {
            *first = interval.upper().clone();
            *reverse = true;
        }
        Some(slot)
    } else {
        None
    };
    let mut text_cache = TextCache::default();
    Some(FiniteRecordDomain {
        count: domain.len_with_cache(&mut text_cache),
        domain,
        objective_slot,
        materialization_work,
        text_cache,
    })
}
