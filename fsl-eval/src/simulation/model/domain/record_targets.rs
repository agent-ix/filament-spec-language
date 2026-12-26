// SPDX-License-Identifier: AGPL-3.0-or-later
//! Intersect required scalar fields without changing a composite's rank order.

use filament_exact::{ClockPlaceReference, IntegerInterval, ObjectReference, Value, ValueType};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use ix_trace_rs::implements;

use super::{Domain, ModelKeyExpansionError, RecordOrders, Space};
use crate::context::EvalContext;
use crate::value::record_targets::RecordTarget;

/// Every value of the composite type `value_type`, in index order; `charge`
/// is called once per value. `None` when the type has no finite space.
///
/// # Errors
///
/// The error of `charge`, or the stop of a construction that exceeded the
/// route's bounds.
#[cfg(test)]
pub(in crate::simulation::model) fn composite_values<E: From<ModelKeyExpansionError>>(
    value_type: &ValueType,
    objects: &[ObjectReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
    ctx: &mut EvalContext<'_>,
    mut charge: impl FnMut() -> Result<(), E>,
) -> Result<Option<Vec<Value>>, E> {
    composite_values_with_clock_references(
        value_type,
        objects,
        &[],
        types,
        orders,
        &[],
        ctx,
        |_| charge(),
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "preserve the shared ordered domain builder and charge hook"
)]
#[implements("FR-206-AC-14")]
pub(in crate::simulation::model) fn composite_values_with_clock_references<
    E: From<ModelKeyExpansionError>,
>(
    value_type: &ValueType,
    objects: &[ObjectReference],
    clock_references: &[ClockPlaceReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
    targets: &[RecordTarget],
    ctx: &mut EvalContext<'_>,
    mut charge: impl FnMut(&mut EvalContext<'_>) -> Result<(), E>,
) -> Result<Option<Vec<Value>>, E> {
    let Some(mut space) =
        Space::of_with_clock_references(value_type, objects, clock_references, types, orders, ctx)?
    else {
        return Ok(None);
    };
    if !targets.is_empty() {
        restrict(&mut space, targets, types, ctx)?;
    }
    let mut values = Vec::new();
    let mut index = 0u128;
    while let Some(value) = space.nth(index, ctx)? {
        // Each candidate is charged after it is built and before its slot is
        // admitted; the charge needs the context mutably between reads.
        charge(ctx)?;
        let mut admission = super::values::Values::new(ctx);
        let pushed = admission.push(&mut values, value);
        admission.required(pushed)?;
        index = index.saturating_add(1);
    }
    Ok(Some(values))
}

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
