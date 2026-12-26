// SPDX-License-Identifier: AGPL-3.0-or-later
//! Intersect required scalar fields without changing a composite's rank order.

use filament_exact::{IntegerInterval, Value, ValueType};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use ix_trace_rs::implements;

use super::{Domain, ModelKeyExpansionError, RecordOrders, RecordTarget, Space};
use crate::context::EvalContext;

#[implements("FR-206-AC-14")]
pub(super) fn restrict(
    space: &mut Space,
    targets: &[RecordTarget],
    types: &TypeEnvironment,
    ctx: &EvalContext<'_>,
) -> Result<(), ModelKeyExpansionError> {
    let Space::Composite {
        declaration,
        fields,
        ..
    } = space
    else {
        return Ok(());
    };
    let Some(record) = types.composite(declaration, ctx.bounds(), ctx.builder())? else {
        return Ok(());
    };
    let CompositeShape::Record(declared) = record.shape() else {
        return Ok(());
    };
    for ((optional, space), field) in fields.iter_mut().zip(declared.iter()) {
        ctx.bounds().poll()?;
        if *optional {
            continue;
        }
        let mut selected = targets
            .iter()
            .filter(|target| match target {
                RecordTarget::Equal(name, _) | RecordTarget::Upper(name, _) => name == field.name(),
            })
            .peekable();
        if selected.peek().is_none() {
            continue;
        }
        match (&mut *space, field.value_type()) {
            (Space::Plain(Domain::Int { .. }), ValueType::Int(interval)) => {
                let (mut lower, mut upper) = (interval.lower(), interval.upper());
                for target in selected {
                    match target {
                        RecordTarget::Equal(_, Value::Integer(value)) => {
                            lower = lower.max(value);
                            upper = upper.min(value);
                        }
                        RecordTarget::Upper(_, value) => upper = upper.min(value),
                        RecordTarget::Equal(_, _) => {}
                    }
                }
                if lower > upper {
                    *space = Space::Enum(Vec::new());
                } else if lower != interval.lower() || upper != interval.upper() {
                    let restricted = ValueType::Int(IntegerInterval::construct(
                        lower.checked_copy(ctx.bounds(), ctx.builder())?,
                        upper.checked_copy(ctx.bounds(), ctx.builder())?,
                        ctx.bounds(),
                        ctx.builder(),
                    )?);
                    if let Some(domain) =
                        Domain::of(&restricted, &[], types, &RecordOrders::new(), ctx)?
                    {
                        *space = Space::Plain(domain);
                    }
                }
            }
            (Space::Plain(Domain::Boolean), ValueType::Boolean) => {
                let mut values = super::values::Values::new(ctx);
                let mut narrowed = Vec::new();
                for value in [false, true] {
                    if selected.clone().all(|target| match target {
                        RecordTarget::Equal(_, Value::Boolean(expected)) => value == *expected,
                        _ => true,
                    }) {
                        let pushed = values.push(&mut narrowed, Value::Boolean(value));
                        values.required(pushed)?;
                    }
                }
                *space = Space::Enum(narrowed);
            }
            (Space::Enum(values), ValueType::Enum(_)) => {
                values.retain(|value| {
                    selected.clone().all(|target| match (value, target) {
                        (Value::Enum(value), RecordTarget::Equal(_, Value::Enum(expected))) => {
                            value.variant() == expected.variant()
                        }
                        _ => true,
                    })
                });
            }
            _ => {}
        }
    }
    Ok(())
}
