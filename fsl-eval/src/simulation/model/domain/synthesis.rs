// SPDX-License-Identifier: AGPL-3.0-or-later
//! Indexed record candidates and direct-field cost order for value synthesis.

use super::values::Values;
use super::{
    choosing, count, product_digits_selected, record_orders, synthesis_text, unrank, Counted,
    Domain, Ranked, Space, TextCache,
};
use crate::context::EvalContext;
use crate::simulation::model::ModelKeyExpansionError;
use filament_exact::{FieldValue, Integer, NodeKey, TextType, Value, ValueType};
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
    text_cache: TextCache,
}

impl FiniteRecordDomain {
    /// Number of candidates, saturated above any synthesis candidate limit.
    pub fn count(&self) -> u128 {
        self.count
    }

    /// Materialize a candidate and its direct objective. A missing candidate
    /// below the count is a construction failure.
    ///
    /// # Errors
    ///
    /// The stop of a construction that exceeded the route's bounds.
    pub fn candidate(
        &mut self,
        index: u128,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<(Value, Option<Integer>)>, ModelKeyExpansionError> {
        let mut values = Values::new(ctx);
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
        let digits = choosing(ctx, false, |origins| {
            product_digits_selected(index, self.radices.iter().copied(), origins)
        })?;
        let Some((digits, _)) = digits else {
            return Ok(None);
        };
        let room = values.capacity(fields.len());
        let mut slots = values.required(room)?;
        for _ in 0..fields.len() {
            let pushed = values.push(&mut slots, FieldValue::Absent);
            values.required(pushed)?;
        }
        let mut key = None;
        for (&slot, digit) in self.order.iter().zip(digits) {
            let (optional, field) = &fields[slot];
            let Some(rank) = digit.checked_sub(u128::from(*optional)) else {
                continue;
            };
            let value = match (
                self.objective_slot == Some(slot),
                &self.descending_upper,
                plain_text(field),
            ) {
                (true, Some(upper), _) => match u64::try_from(rank) {
                    Ok(offset) => {
                        let difference = values.integer_sub(upper, &Integer::from(offset));
                        Some(Value::Integer(values.required(difference)?))
                    }
                    Err(_) => None,
                },
                (_, _, Some(text)) if synthesis_text::supports(text.profile()) =>
                {
                    synthesis_text::candidate(text, rank, ctx)?
                }
                _ => unrank(Ranked::Space(field, rank), &mut self.text_cache, ctx)?,
            };
            let Some(value) = value else {
                return Ok(None);
            };
            if self.objective_slot == Some(slot) {
                let Value::Integer(objective) = &value else {
                    return Ok(None);
                };
                let copied = values.integer_copy(objective);
                key = Some(values.required(copied)?);
            }
            slots[slot] = FieldValue::Present(value);
        }
        let value = values.composite_value(declaration, slots);
        Ok(Some((values.required(value)?, key)))
    }
}

/// Prepare a finite record of bounded integer, Boolean, enum or bounded Text
/// fields. `declared` supplies field order for records whose slots use key
/// order. A direct objective names a required integer field and direction.
///
/// # Errors
///
/// The stop of a preparation that exceeded the route's bounds. `Ok(None)` is a
/// type this synthesis cannot enumerate.
#[implements("FSpec-FR-194-AC-4")]
pub fn finite_record_domain(
    value_type: &ValueType,
    types: &TypeEnvironment,
    declared: &BTreeMap<NodeKey, Vec<String>>,
    objective: Option<(&str, bool)>,
    ctx: &EvalContext<'_>,
) -> Result<Option<FiniteRecordDomain>, ModelKeyExpansionError> {
    let ValueType::Composite(key) = value_type else {
        return Ok(None);
    };
    let mut values = Values::new(ctx);
    let row = values.composite(types, key);
    let Some(Some(row)) = row else {
        return values.stopped.take().map_or(Ok(None), Err);
    };
    let CompositeShape::Record(fields) = row.shape() else {
        return Ok(None);
    };
    prepare_record_domain(value_type, types, declared, objective, fields, ctx)
}

fn prepare_record_domain(
    value_type: &ValueType,
    types: &TypeEnvironment,
    declared: &BTreeMap<NodeKey, Vec<String>>,
    objective: Option<(&str, bool)>,
    fields: &[FieldDeclaration],
    ctx: &EvalContext<'_>,
) -> Result<Option<FiniteRecordDomain>, ModelKeyExpansionError> {
    if fields.iter().any(|field| {
        !matches!(
            field.value_type(),
            ValueType::Boolean | ValueType::Int(_) | ValueType::Enum(_) | ValueType::Text(_)
        )
    }) {
        return Ok(None);
    }
    let orders = record_orders(types, declared, ctx)?;
    let Some(domain) = Domain::of(value_type, &[], types, &orders, ctx)? else {
        return Ok(None);
    };
    let Domain::Space(space) = &domain else {
        return Ok(None);
    };
    let Space::Composite {
        fields: slots,
        order,
        ..
    } = space.as_ref()
    else {
        return Ok(None);
    };
    let mut values = Values::new(ctx);
    let mut order = order.clone();
    let (objective_slot, descending_upper) = if let Some((name, descending)) = objective {
        let Some(slot) = fields.iter().position(|field| field.name() == name) else {
            return Ok(None);
        };
        let ValueType::Int(interval) = fields[slot].value_type() else {
            return Ok(None);
        };
        let Some((optional, _)) = slots.get(slot) else {
            return Ok(None);
        };
        if *optional {
            return Ok(None);
        }
        let Some(position) = order.iter().position(|index| *index == slot) else {
            return Ok(None);
        };
        order[..=position].rotate_right(1);
        let upper = if descending {
            let copied = values.integer_copy(interval.upper());
            Some(values.required(copied)?)
        } else {
            None
        };
        (Some(slot), upper)
    } else {
        (None, None)
    };
    let mut text_cache = TextCache::default();
    let mut radices = Vec::new();
    for slot in &order {
        let (optional, field) = &slots[*slot];
        let count = match plain_text(field).and_then(synthesis_text::cardinality) {
            Some(count) => count,
            None => count(Counted::Space(field), &mut text_cache, ctx)?,
        };
        let radix = count.saturating_add(u128::from(*optional));
        let pushed = values.push(&mut radices, radix);
        values.required(pushed)?;
    }
    let count = radices.iter().copied().fold(1_u128, u128::saturating_mul);
    Ok(Some(FiniteRecordDomain {
        domain,
        order,
        radices,
        count,
        objective_slot,
        descending_upper,
        text_cache,
    }))
}

/// The text domain of a plain text field, if `field` is one.
fn plain_text(field: &Space) -> Option<&TextType> {
    let Space::Plain(domain) = field else {
        return None;
    };
    match &**domain {
        Domain::Text(text) => Some(text),
        _ => None,
    }
}
