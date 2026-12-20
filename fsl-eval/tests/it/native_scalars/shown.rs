// SPDX-License-Identifier: AGPL-3.0-or-later
//! Value-bearing text for test assertions. Outside the kernel's own tests a
//! `Value`'s `Debug` names only its kind, so two different integers format
//! alike; these render the scalar payloads, whose own `Debug` carries them.

use filament_eval::FamilyOutcome;
use filament_exact::{Outcome, Value};

/// `value` with its payload: scalars by their payload's `Debug`, options and
/// collections by their members, and every other kind by its kind alone.
pub(crate) fn value(value: &Value) -> String {
    match value {
        Value::Boolean(value) => format!("Boolean({value})"),
        Value::Integer(value) => format!("{value:?}"),
        Value::Rational(value) => format!("{value:?}"),
        Value::Decimal(value) => format!("{value:?}"),
        Value::Float(value) => format!("{value:?}"),
        Value::Quantity(value) => format!("{value:?}"),
        Value::String(value) => format!("String({value:?})"),
        Value::Text(value) => format!("Text({:?})", value.retained()),
        Value::Bytes(value) => format!("Bytes({:?})", value.as_slice()),
        Value::Uuid(value) => format!("Uuid({value})"),
        Value::Timestamp(value) => format!("Timestamp({value})"),
        Value::Enum(value) => format!("{value:?}"),
        Value::Option(option) => match option.payload() {
            Some(payload) => format!("Some({})", self::value(payload)),
            None => "None".to_owned(),
        },
        Value::Collection(collection) => format!(
            "Collection[{}]",
            collection
                .elements()
                .iter()
                .map(self::value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        other => format!("{other:?}"),
    }
}

/// `outcome` with a completed value rendered by [`value`].
pub(crate) fn outcome(outcome: &Outcome<Value>) -> String {
    match outcome {
        Outcome::Completed(completed) => format!("Completed({})", value(completed)),
        Outcome::Stopped(stop) => format!("Stopped({stop:?})"),
    }
}

/// `outcome` with a kernel outcome rendered by [`self::outcome`].
pub(crate) fn family(family: &FamilyOutcome<Value>) -> String {
    match family {
        FamilyOutcome::Evaluated(evaluated) => format!("Evaluated({})", outcome(evaluated)),
        other => format!("{other:?}"),
    }
}
