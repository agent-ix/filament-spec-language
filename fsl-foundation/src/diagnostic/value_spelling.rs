// SPDX-License-Identifier: AGPL-3.0-or-later
//! The complete diagnostic spelling of a kernel value, written from its
//! public parts.
//!
//! The kernel's own `Debug` of a value names only its kind outside the
//! kernel's tests, so a refusal detail or message that shows a value spells
//! it here. The walk keeps its pending parts on a heap worklist, so a deeply
//! nested value spells without a call stack proportional to its depth, and
//! every integer and key is rendered through the kernel's bounded entries.

use super::{unit_spelling, Spelling};
use crate::native_allocation::try_grow_vec;
use alloc::{format, string::String, vec::Vec};
use core::fmt::Write;
use filament_exact::{FieldValue, Stop, Value};

/// One pending piece of a value spelling.
enum Part<'a> {
    Value(&'a Value),
    Slot(&'a FieldValue),
    Text(&'static str),
}

impl Spelling<'_> {
    /// The complete spelling of `value`: scalars by their exact payload,
    /// identities by their canonical key spelling, and options, composites,
    /// unions, collections and maps by their members in held order.
    ///
    /// # Errors
    /// The kernel stop when the cancel or a bound stops the walk or the
    /// spelling of one of its parts.
    pub fn value(&self, value: &Value) -> Result<String, Stop> {
        let mut out = String::new();
        let mut pending = alloc::vec![Part::Value(value)];
        while let Some(part) = pending.pop() {
            self.bounds.poll()?;
            match part {
                Part::Text(text) => out.push_str(text),
                Part::Slot(FieldValue::Present(value)) => pending.push(Part::Value(value)),
                Part::Slot(FieldValue::Absent) => out.push_str("absent"),
                Part::Slot(FieldValue::Null) => out.push_str("null"),
                Part::Value(value) => self.value_part(value, &mut out, &mut pending)?,
            }
        }
        Ok(out)
    }

    /// Write `value`'s own spelling to `out` and push its members, last
    /// first, so they pop in held order.
    fn value_part<'v>(
        &self,
        value: &'v Value,
        out: &mut String,
        pending: &mut Vec<Part<'v>>,
    ) -> Result<(), Stop> {
        // `String`'s `fmt::Write` never fails.
        let _ = match value {
            Value::UnavailableSequenceOccurrence => write!(out, "unavailable"),
            Value::Boolean(value) => write!(out, "{value}"),
            Value::Integer(value) => write!(out, "{}", self.integer(value)?),
            Value::Rational(value) => write!(out, "{}", self.rational(value)?),
            Value::Decimal(value) => {
                let normalized = value.normalized();
                write!(
                    out,
                    "{}e-{}",
                    self.integer(normalized.coefficient())?,
                    normalized.scale()
                )
            }
            Value::Float(value) => write!(out, "{value:?}"),
            Value::Quantity(value) => write!(
                out,
                "{} {}",
                self.rational(value.magnitude())?,
                unit_spelling(value.unit(), self)?
            ),
            Value::Text(value) => write!(out, "{:?}", value.retained()),
            Value::String(value) => write!(out, "{:?}", value.as_str()),
            Value::Bytes(value) => write!(out, "{:?}", value.as_slice()),
            Value::JsonObject(value) => write!(out, "{}", value.canonical_text()),
            Value::ClockReference(value) => write!(
                out,
                "{}@{:?}",
                self.key(value.universe().root_type())?,
                value.text()
            ),
            Value::Uuid(value) => write!(out, "{value}"),
            Value::Timestamp(value) => write!(out, "{value}"),
            Value::Enum(value) => write!(
                out,
                "{}.{}",
                self.key(value.variant().owner())?,
                value.variant().case()
            ),
            Value::Population(value) => write!(out, "population {}", self.key(value.node())?),
            Value::Reference(value) => write!(out, "{}", value.object()),
            Value::Option(option) => match option.payload() {
                None => write!(out, "none"),
                Some(payload) => {
                    out.push_str("some(");
                    pending.push(Part::Text(")"));
                    pending.push(Part::Value(payload));
                    Ok(())
                }
            },
            Value::Composite(composite) => {
                out.push_str(&self.key(composite.declaration())?);
                out.push_str(" { ");
                pending.push(Part::Text(" }"));
                push_listed(pending, composite.slots().iter().map(Part::Slot))?;
                Ok(())
            }
            Value::Union(union) => {
                let variant = union.member().variant();
                out.push_str(&format!(
                    "{}.{}(",
                    self.key(variant.owner())?,
                    variant.case()
                ));
                pending.push(Part::Text(")"));
                push_listed(pending, union.payload().iter().map(Part::Value))?;
                Ok(())
            }
            Value::Collection(collection) => {
                out.push('[');
                pending.push(Part::Text("]"));
                push_listed(pending, collection.elements().iter().map(Part::Value))?;
                Ok(())
            }
            Value::Map(map) => {
                out.push('{');
                pending.push(Part::Text("}"));
                let entries = map.entries();
                try_grow_vec(pending, entries.len().saturating_mul(4)).map_err(Stop::Physical)?;
                for (index, (key, value)) in entries.iter().enumerate().rev() {
                    pending.push(Part::Value(value));
                    pending.push(Part::Text(": "));
                    pending.push(Part::Value(key));
                    if index > 0 {
                        pending.push(Part::Text(", "));
                    }
                }
                Ok(())
            }
        };
        Ok(())
    }
}

/// Push `parts` separated by `, ` so they pop in the order given.
fn push_listed<'v, I>(pending: &mut Vec<Part<'v>>, parts: I) -> Result<(), Stop>
where
    I: DoubleEndedIterator<Item = Part<'v>> + ExactSizeIterator,
{
    let count = parts.len();
    try_grow_vec(pending, count.saturating_mul(2)).map_err(Stop::Physical)?;
    for (index, part) in parts.enumerate().rev() {
        pending.push(part);
        if index > 0 {
            pending.push(Part::Text(", "));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_context::context;
    use alloc::string::ToString;
    use filament_exact::{Integer, OptionValue, ValueType};

    #[test]
    fn an_integer_beyond_the_native_range_spells_every_digit() {
        let (bounds, storage) = context();
        let digits = "123456789012345678901234567890123456789012345678901234567890";
        let integer = Integer::parse_canonical(digits, &bounds, &storage).expect("canonical");
        let spelling = Spelling::new(&bounds, &storage);
        assert_eq!(
            spelling.value(&Value::Integer(integer)).expect("spells"),
            digits
        );
    }

    #[test]
    fn nested_options_spell_each_level_without_a_deep_call_stack() {
        let (bounds, storage) = context();
        let depth = 2_000;
        let mut value_type = ValueType::Boolean;
        let mut value = Value::Boolean(true);
        for _ in 0..depth {
            let payload_type = value_type;
            value_type = ValueType::option(
                payload_type
                    .checked_copy(&bounds, &storage)
                    .expect("copies"),
                &bounds,
                &storage,
            )
            .expect("option type");
            value = OptionValue::construct_admitted(payload_type, Some(value), &bounds, &storage)
                .completed()
                .expect("option value");
        }
        let expected = "some(".repeat(depth) + "true" + &")".repeat(depth);
        let text = std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(64 * 1024)
                .spawn_scoped(scope, || spelling_of(&value, &bounds, &storage))
                .expect("spawns")
                .join()
                .expect("spells on a small stack")
        });
        assert_eq!(text, expected);
    }

    fn spelling_of(
        value: &Value,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> alloc::string::String {
        Spelling::new(bounds, storage)
            .value(value)
            .expect("spells")
            .to_string()
    }
}
