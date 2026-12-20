// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned match step-label slot selection and typed text decoding.

use ix_trace_rs::implements;

use filament_checked::model::hyper::StepRead;
use filament_checked::model::hyper::{decodable_argument, STUTTER_TEXT};
use filament_exact::{
    Bounds, Integer, OptionValue, Outcome, Stop, StorageBudget, Value, ValueType,
};

use fsl_eval::hyper::StepLabel;
use fsl_eval::simulation::model::parse_reference;

/// A construction that does not conform reads as no value; any other kernel
/// stop is carried.
fn conforming<T>(result: Result<T, Stop>) -> Result<Option<T>, Stop> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Semantic(_)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// A typed option over `payload` holding `present`, or no value when the
/// payload does not conform.
fn option(
    payload: &ValueType,
    present: Option<Value>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Value>, Stop> {
    let payload = payload.checked_copy(bounds, storage)?;
    match OptionValue::construct(payload, present, bounds, storage) {
        Outcome::Completed(value) => Ok(Some(value)),
        Outcome::Stopped(stop) => conforming(Err(stop)),
    }
}

/// The value `read` takes over `label` (FR-487): the step's operation text or
/// `stutter` for an operation, and for a receiver or an argument an option
/// that is none at the stutter, at a step with no receiver and at a step of
/// another operation, and otherwise holds the decoded text. `None` when the
/// label does not decode at the slot's type.
///
/// # Errors
///
/// The kernel stop of a value construction under `bounds` and `storage`.
#[implements("FR-487-AC-4", "FR-487-AC-11")]
pub(crate) fn slot_value(
    read: &StepRead,
    label: &StepLabel<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Value>, Stop> {
    match (read, label) {
        (_, StepLabel::Ended) | (StepRead::Stutter, _) => Ok(None),
        (StepRead::Operation { .. }, StepLabel::Stutter) => {
            conforming(Value::string(STUTTER_TEXT, bounds, storage))
        }
        (StepRead::Operation { .. }, StepLabel::Operation(step)) => {
            conforming(Value::string(step.operation(), bounds, storage))
        }
        (StepRead::Receiver { object, .. }, label) => {
            let payload = ValueType::Reference(object.clone());
            let present = match label {
                StepLabel::Stutter | StepLabel::Ended => None,
                StepLabel::Operation(step) => match step.receiver() {
                    None => None,
                    Some(text) => match parse_reference(text, bounds, storage)? {
                        Some(reference) => Some(Value::Reference(reference)),
                        None => return Ok(None),
                    },
                },
            };
            option(&payload, present, bounds, storage)
        }
        (StepRead::Argument(argument), label) => {
            let payload = argument.parameter_type();
            let present = match label {
                StepLabel::Stutter | StepLabel::Ended => None,
                StepLabel::Operation(step) => {
                    let Ok(operation) = operation_text(argument.operation()) else {
                        return Ok(None);
                    };
                    if step.operation() != operation {
                        return option(payload, None, bounds, storage);
                    }
                    let Some(text) = step.arguments().get(argument.index()) else {
                        return Ok(None);
                    };
                    match decode(text, payload, bounds, storage)? {
                        Some(value) => Some(value),
                        None => return Ok(None),
                    }
                }
            };
            option(payload, present, bounds, storage)
        }
    }
}

fn operation_text(
    operation: &filament_checked::model::operation::OperationKey,
) -> Result<String, filament_canonical::Error> {
    fsl_semantics::model::key::declaration_identity_text(&filament_checked::key::DeclarationKey {
        package: operation.declaring.package.clone(),
        node: format!(
            "{}/{}",
            operation.declaring.node,
            operation.operation.as_str()
        ),
    })
}

/// The value of declared type `value_type` that `text` writes in FR-181's
/// typed canonical form, for the types [`decodable_argument`] admits. Any
/// other type has no decoding, and `None` stands for it as for a malformed text.
/// `#[string_edge]`: reads the canonical text the model's own encoder wrote.
///
/// # Errors
///
/// The kernel stop of a value construction under `bounds` and `storage`.
#[ix_trace_rs::string_edge]
pub(super) fn decode(
    text: &str,
    value_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Value>, Stop> {
    if !decodable_argument(value_type) {
        return Ok(None);
    }
    // The payload type of every option layer, outermost first; the text
    // of each is unwrapped on the way in and its value wrapped on the way out.
    let mut payloads: Vec<&ValueType> = Vec::new();
    let mut text = text;
    let mut value_type = value_type;
    let mut innermost = loop {
        let ValueType::Option(payload) = value_type else {
            match decode_scalar(text, value_type, bounds, storage)? {
                Some(value) => break value,
                None => return Ok(None),
            }
        };
        let Some(inner) = text
            .strip_prefix(r#"{"type":"option","value":"#)
            .and_then(|inner| inner.strip_suffix('}'))
        else {
            return Ok(None);
        };
        if inner == "null" {
            match option(payload, None, bounds, storage)? {
                Some(none) => break none,
                None => return Ok(None),
            }
        }
        payloads.try_reserve(1).map_err(|_| {
            Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            })
        })?;
        payloads.push(&**payload);
        text = inner;
        value_type = &**payload;
    };
    while let Some(payload) = payloads.pop() {
        match option(payload, Some(innermost), bounds, storage)? {
            Some(value) => innermost = value,
            None => return Ok(None),
        }
    }
    Ok(Some(innermost))
}

/// The value of the non-option type `value_type` that `text` writes, for
/// the scalar types [`decodable_argument`] admits.
fn decode_scalar(
    text: &str,
    value_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Value>, Stop> {
    let value = match value_type {
        ValueType::Boolean => match text {
            r#"{"type":"boolean","value":true}"# => Value::Boolean(true),
            r#"{"type":"boolean","value":false}"# => Value::Boolean(false),
            _ => return Ok(None),
        },
        ValueType::Integer | ValueType::Int(_) => {
            let Some(digits) = text
                .strip_prefix(r#"{"type":"integer","value":""#)
                .and_then(|digits| digits.strip_suffix(r#""}"#))
            else {
                return Ok(None);
            };
            match conforming(Integer::parse_canonical(digits, bounds, storage))? {
                Some(integer) => Value::Integer(integer),
                None => return Ok(None),
            }
        }
        ValueType::String => {
            let Some(literal) = text
                .strip_prefix(r#"{"type":"text","value":"#)
                .and_then(|literal| literal.strip_suffix('}'))
            else {
                return Ok(None);
            };
            let Some(unquoted) = unquote(literal) else {
                return Ok(None);
            };
            match conforming(Value::string(&unquoted, bounds, storage))? {
                Some(string) => string,
                None => return Ok(None),
            }
        }
        ValueType::Reference(_) => match parse_reference(text, bounds, storage)? {
            Some(reference) => Value::Reference(reference),
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    Ok(value_type.admits(&value, bounds, storage)?.then_some(value))
}

/// The string that the RFC 8785 string literal `literal` writes.
fn unquote(literal: &str) -> Option<String> {
    let body = literal.strip_prefix('"')?.strip_suffix('"')?;
    let mut text = String::with_capacity(body.len());
    let mut characters = body.chars();
    while let Some(character) = characters.next() {
        if character != '\\' {
            text.push(character);
            continue;
        }
        match characters.next()? {
            '"' => text.push('"'),
            '\\' => text.push('\\'),
            'b' => text.push('\u{8}'),
            'f' => text.push('\u{c}'),
            'n' => text.push('\n'),
            'r' => text.push('\r'),
            't' => text.push('\t'),
            'u' => {
                let digits: String = characters.by_ref().take(4).collect();
                if digits.len() != 4 {
                    return None;
                }
                text.push(char::from_u32(u32::from_str_radix(&digits, 16).ok()?)?);
            }
            _ => return None,
        }
    }
    Some(text)
}
