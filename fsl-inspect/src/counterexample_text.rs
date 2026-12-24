// SPDX-License-Identifier: AGPL-3.0-or-later
//! The text lines of a refuted claim's counterexample: each step's operation
//! and the fields it changed, enum cases by name.

use std::collections::BTreeMap;

use serde_json::Value;

/// Object field values by `(object, field)`, in the order the state lists them.
type Fields = BTreeMap<(String, String), String>;

/// The text lines (no line ends) for a counterexample with a `prefix` or `loop` of transition
/// steps, or `None` when the value has neither (the caller then prints the
/// canonical JSON). The first step lists every field of its state; a later
/// step lists the fields that differ from the step before it. A step whose
/// state key cannot be read lists the operation only.
#[ix_trace_rs::string_edge]
pub fn counterexample_lines(counterexample: &Value) -> Option<Vec<String>> {
    let sections = [("prefix", "step"), ("loop", "loop step")];
    let steps_of = |name: &str| counterexample.get(name).and_then(Value::as_array);
    if sections
        .iter()
        .all(|(name, _)| steps_of(name).is_none_or(Vec::is_empty))
    {
        return None;
    }
    let mut lines = vec!["  counterexample:".to_owned()];
    let mut previous: Option<Fields> = None;
    for (name, label) in sections {
        for (index, step) in steps_of(name).into_iter().flatten().enumerate() {
            lines.push(format!(
                "    {label} {}: {}",
                index + 1,
                transition_text(step.get("transition"))
            ));
            let Some(fields) = step
                .get("post_state")
                .and_then(|state| state.get("key"))
                .and_then(Value::as_str)
                .and_then(state_fields)
            else {
                previous = None;
                continue;
            };
            for ((object, field), value) in &fields {
                let unchanged = previous
                    .as_ref()
                    .is_some_and(|before| before.get(&(object.clone(), field.clone())) == Some(value));
                if !unchanged {
                    lines.push(format!("      {object}.{field} = {value}"));
                }
            }
            previous = Some(fields);
        }
    }
    Some(lines)
}

/// `Type::operation on receiver` for a transition, or its type tag.
#[ix_trace_rs::string_edge]
fn transition_text(transition: Option<&Value>) -> String {
    let Some(transition) = transition else {
        return "transition".to_owned();
    };
    let Some(operation) = transition.get("operation").and_then(Value::as_str) else {
        return transition
            .get("type")
            .and_then(Value::as_str)
            .unwrap_or("transition")
            .to_owned();
    };
    let mut segments = operation.rsplit('/');
    let name = segments.next().unwrap_or(operation);
    let owner = segments.next();
    let operation = owner.map_or_else(|| name.to_owned(), |owner| format!("{owner}::{name}"));
    match transition
        .get("receiver")
        .and_then(|receiver| receiver.get("identity"))
        .and_then(Value::as_str)
    {
        Some(identity) => format!("{operation} on {}", identity_text(identity)),
        None => operation,
    }
}

/// An object identity: the hex of its UTF-8 text when it is that, else as is.
#[ix_trace_rs::string_edge]
fn identity_text(identity: &str) -> String {
    if identity.is_empty() || identity.len() % 2 != 0 {
        return identity.to_owned();
    }
    let bytes: Option<Vec<u8>> = (0..identity.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(identity.get(at..at + 2)?, 16).ok())
        .collect();
    bytes
        .and_then(|bytes| String::from_utf8(bytes).ok())
        .filter(|text| text.chars().all(|c| !c.is_control()))
        .unwrap_or_else(|| identity.to_owned())
}

/// Every object field of the state `key` spells, by object and field name.
#[ix_trace_rs::string_edge]
fn state_fields(key: &str) -> Option<Fields> {
    let key = fsl_replay::shared_wire::state_key_from_text(key)?;
    let state: Value = serde_json::from_slice(key.as_bytes()).ok()?;
    let mut fields = Fields::new();
    for population in state.get("semantic")?.get("entries")?.as_array()? {
        let objects = population
            .get("value")
            .and_then(|value| value.get("entries"))
            .and_then(Value::as_array);
        for entry in objects.into_iter().flatten() {
            let Some(identity) = entry
                .get("key")
                .and_then(|key| key.get("identity"))
                .and_then(Value::as_str)
            else {
                continue;
            };
            let object = identity_text(identity);
            let record = entry
                .get("value")
                .and_then(|value| value.get("fields"))
                .and_then(Value::as_array);
            for field in record.into_iter().flatten() {
                if let (Some(name), Some(value)) = (
                    field.get("name").and_then(Value::as_str),
                    field.get("value"),
                ) {
                    fields.insert((object.clone(), name.to_owned()), value_text(value));
                }
            }
        }
    }
    Some(fields)
}

/// A field value: an enum by its case name, a scalar by its value, anything
/// else as its JSON.
fn value_text(value: &Value) -> String {
    let member = match value.get("type").and_then(Value::as_str) {
        Some("enum") => value.get("member"),
        _ => value.get("value"),
    };
    match member {
        Some(Value::String(text)) => text.clone(),
        Some(other) if !other.is_object() && !other.is_array() => other.to_string(),
        _ => value.to_string(),
    }
}
