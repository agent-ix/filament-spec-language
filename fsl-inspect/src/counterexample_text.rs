// SPDX-License-Identifier: AGPL-3.0-or-later
//! The text lines of a refuted claim's counterexample: each step's operation
//! and the fields it changed, enum cases by name.

use std::collections::BTreeMap;

use fsl_replay::shared_wire::StateLocus;
use ix_trace_rs::implements;
use serde_json::Value;

use crate::counterexample_view::{
    document_identity, model_state, TraceCounterexampleView, TraceStep, SECTIONS,
};
use crate::CounterexampleOperations;

/// Object field values by `(object, field)`, in the order the state lists them.
type Fields = BTreeMap<(String, String), String>;

/// The text lines (no line ends) for a counterexample with a `prefix` or `loop` of transition
/// steps, or `None` when the value has neither (the caller then prints the
/// canonical JSON). The first step lists every field of its state; a later
/// step lists the fields that differ from the step before it. A step whose
/// state key cannot be read lists the operation only.
#[ix_trace_rs::string_edge]
pub fn counterexample_lines(counterexample: &Value) -> Option<Vec<String>> {
    lines_with_operations(counterexample, &CounterexampleOperations::default())
}

#[implements("FR-865-AC-27")]
pub(crate) fn lines_with_operations(
    counterexample: &Value,
    operations: &CounterexampleOperations,
) -> Option<Vec<String>> {
    let steps_of = |name: &str| counterexample.get(name).and_then(Value::as_array);
    if SECTIONS
        .iter()
        .all(|(name, _)| steps_of(name).is_none_or(Vec::is_empty))
    {
        return None;
    }
    let mut text = Text::new(operations);
    for (name, label) in SECTIONS {
        for (index, step) in steps_of(name).into_iter().flatten().enumerate() {
            if let Some(document) = step.get("document").and_then(document_identity) {
                text.observed(label, index, document);
            } else {
                text.model(label, index, step.get("transition"), || {
                    decode_state_fields(step.get("post_state")?)
                });
            }
        }
    }
    Some(text.lines)
}

pub(crate) fn view_lines(
    view: &TraceCounterexampleView<'_>,
    operations: &CounterexampleOperations,
) -> Vec<String> {
    let mut text = Text::new(operations);
    for ((_, label), steps) in SECTIONS.into_iter().zip(view.sections()) {
        for (index, step) in steps.iter().enumerate() {
            match step {
                TraceStep::Observed { document } => {
                    text.observed(
                        label,
                        index,
                        document_identity(document).unwrap_or_default(),
                    );
                }
                TraceStep::Model {
                    transition,
                    state_value,
                    ..
                } => {
                    text.model(label, index, Some(transition), || {
                        state_fields(&serde_json::from_str(state_value.as_ref()?.raw.get()).ok()?)
                    });
                }
            }
        }
    }
    text.lines
}

struct Text<'a> {
    lines: Vec<String>,
    previous: Option<Fields>,
    operations: &'a CounterexampleOperations,
}

impl<'a> Text<'a> {
    fn new(operations: &'a CounterexampleOperations) -> Self {
        Self {
            lines: vec!["  counterexample:".to_owned()],
            previous: None,
            operations,
        }
    }

    fn push(&mut self, label: &str, index: usize, description: &str) {
        self.lines
            .push(format!("    {label} {}: {description}", index + 1));
    }

    fn observed(&mut self, label: &str, index: usize, document: &str) {
        if document
            .chars()
            .any(|c| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}'))
        {
            self.push(label, index, &format!("{document:?}"));
        } else {
            self.push(label, index, document);
        }
    }

    fn model(
        &mut self,
        label: &str,
        index: usize,
        transition: Option<&Value>,
        fields: impl FnOnce() -> Option<Fields>,
    ) {
        self.push(label, index, &transition_text(transition, self.operations));
        let fields = fields();
        for ((object, field), value) in fields.iter().flatten() {
            let unchanged = self
                .previous
                .as_ref()
                .is_some_and(|before| before.get(&(object.clone(), field.clone())) == Some(value));
            if !unchanged {
                self.lines.push(format!("      {object}.{field} = {value}"));
            }
        }
        self.previous = fields;
    }
}

/// `Type::operation(arguments) on receiver` for a transition, or its type tag.
#[ix_trace_rs::string_edge]
fn transition_text(transition: Option<&Value>, operations: &CounterexampleOperations) -> String {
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
    let mut label = owner.map_or_else(|| name.to_owned(), |owner| format!("{owner}::{name}"));
    if let Some(arguments) = transition
        .get("arguments")
        .and_then(Value::as_array)
        .filter(|arguments| !arguments.is_empty())
    {
        let names = operations.parameters(operation, arguments.len());
        label.push('(');
        for (index, argument) in arguments.iter().enumerate() {
            if index > 0 {
                label.push_str(", ");
            }
            if let Some(names) = names {
                label.push_str(&names[index]);
                label.push_str(" = ");
            }
            label.push_str(&argument_text(argument));
        }
        label.push(')');
    }
    match transition
        .get("receiver")
        .and_then(|receiver| receiver.get("identity"))
        .and_then(Value::as_str)
    {
        Some(identity) => format!("{label} on {}", identity_text(identity)),
        None => label,
    }
}

fn argument_text(argument: &Value) -> String {
    if matches!(
        argument.get("type").and_then(Value::as_str),
        Some("text" | "string")
    ) {
        if let Some(text) = argument.get("value").filter(|text| text.is_string()) {
            return text.to_string();
        }
    }
    value_text(argument)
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
fn decode_state_fields(locus: &Value) -> Option<Fields> {
    let key = StateLocus::read(locus).ok()?;
    let bytes = key.key().as_bytes();
    let parsed = filament_canonical::read(bytes, bytes.len() as u64).ok()?;
    let semantic = model_state(parsed.root()).or_else(|| parsed.root().get("semantic"))?;
    let bytes = filament_canonical::to_vec(
        &semantic,
        filament_canonical::Limits::new(bytes.len() as u64),
    )
    .ok()?;
    state_fields(&serde_json::from_slice(&bytes).ok()?)
}

fn state_fields(semantic: &Value) -> Option<Fields> {
    let mut fields = Fields::new();
    for population in semantic.get("entries")?.as_array()? {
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
