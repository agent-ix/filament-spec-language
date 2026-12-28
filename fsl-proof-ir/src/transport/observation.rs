// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare active observation transcripts independently of expression equality.

use filament_exact::{
    compare_bytes, planned_equality, Bounds, Outcome, Stop, StorageBudget, Value,
};

use super::{push, AdmittedValue, Occurrence, TransportError};

pub(super) fn equal(
    left: &AdmittedValue<'_, '_, '_>,
    right: &AdmittedValue<'_, '_, '_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, TransportError> {
    let mut events = Vec::new();
    let mut lease = storage.reserve(0)?;
    left.walk(bounds, storage, |event| {
        push(&mut events, &mut lease, storage, event)
    })?;
    let mut remaining = events.into_iter();
    let mut equal = true;
    right.walk(bounds, storage, |event| {
        if let Some(left) = remaining.next() {
            equal &= same(left, event, bounds, storage)?;
        } else {
            equal = false;
        }
        Ok(())
    })?;
    Ok(equal && remaining.next().is_none())
}

fn same(
    left: Occurrence<'_>,
    right: Occurrence<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    use Occurrence::*;
    Ok(match (left, right) {
        (Enter(left, at_left), Enter(right, at_right)) => left == right && at_left == at_right,
        (Exact(left), Exact(right)) => same_native(left, right, bounds, storage)?,
        (Unicode(left), Unicode(right)) => left == right,
        (Octet(left), Octet(right)) => left == right,
        (JsonBoolean(left), JsonBoolean(right)) => left == right,
        (JsonNumber(left), JsonNumber(right)) => left == right,
        (PopulationComplete(left), PopulationComplete(right)) => left == right,
        (PopulationMember(left), PopulationMember(right)) => left == right,
        (
            PopulationRelationship(left_index, left, left_complete),
            PopulationRelationship(right_index, right, right_complete),
        ) => {
            left_index == right_index
                && left.package == right.package
                && left.node == right.node
                && left_complete == right_complete
        }
        (RelationshipLink(li, lj, left), RelationshipLink(ri, rj, right)) => {
            li == ri && lj == rj && left == right
        }
        (Arm(left), Arm(right)) => left == right,
        (Field(left, state_left), Field(right, state_right)) => {
            left == right && state_left == state_right
        }
        (Count(left), Count(right)) => left == right,
        (Unavailable, Unavailable) => true,
        (Exit(left), Exit(right)) => left == right,
        _ => false,
    })
}

fn same_native(
    left: &Value,
    right: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    let same_text = |left: &str, right: &str| {
        compare_bytes(left.as_bytes(), right.as_bytes(), bounds, storage).map(|order| order.is_eq())
    };
    match (left, right) {
        (Value::Float(left), Value::Float(right)) => {
            Ok(left.width() == right.width() && left.bits() == right.bits())
        }
        (Value::Decimal(left_decimal), Value::Decimal(right_decimal))
            if left_decimal.representation().scale() != right_decimal.representation().scale() =>
        {
            Ok(false)
        }
        (Value::Quantity(left_quantity), Value::Quantity(right_quantity))
            if left_quantity.unit() != right_quantity.unit() =>
        {
            Ok(false)
        }
        (Value::Text(left), Value::Text(right)) => {
            let original = left.payload();
            let reconstructed = right.payload();
            Ok(left.text_type() == right.text_type()
                && original.provenance() == reconstructed.provenance()
                && same_text(original.as_str(), reconstructed.as_str())?
                && same_text(left.retained(), right.retained())?)
        }
        (Value::String(left), Value::String(right)) => same_text(left.as_str(), right.as_str()),
        (Value::Bytes(left), Value::Bytes(right)) => {
            compare_bytes(left.as_slice(), right.as_slice(), bounds, storage)
                .map(|order| order.is_eq())
        }
        (Value::Reference(left), Value::Reference(right)) => Ok(left == right),
        (Value::ClockReference(left), Value::ClockReference(right)) => {
            Ok(left.universe() == right.universe() && same_text(left.text(), right.text())?)
        }
        (Value::Enum(left_member), Value::Enum(right_member))
            if left_member.rank() != right_member.rank() =>
        {
            Ok(false)
        }
        (Value::Population(left), Value::Population(right)) => Ok(left == right),
        (Value::Boolean(_), Value::Boolean(_))
        | (Value::Integer(_), Value::Integer(_))
        | (Value::Rational(_), Value::Rational(_))
        | (Value::Decimal(_), Value::Decimal(_))
        | (Value::Quantity(_), Value::Quantity(_))
        | (Value::Enum(_), Value::Enum(_))
        | (Value::Uuid(_), Value::Uuid(_))
        | (Value::Timestamp(_), Value::Timestamp(_))
        | (Value::JsonObject(_), Value::JsonObject(_)) => {
            match planned_equality(left, right, bounds, storage) {
                Outcome::Completed(equal) => Ok(equal),
                Outcome::Stopped(stop) => Err(stop),
            }
        }
        _ => Ok(false),
    }
}
