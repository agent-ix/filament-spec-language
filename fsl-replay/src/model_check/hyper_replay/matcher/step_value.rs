// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned match step-label slot selection and typed text decoding.

use ix_trace_rs::implements;
use std::str::FromStr;

use filament_checked::model::hyper::StepRead;
use filament_exact::{Integer, OptionValue, Value, ValueType};
use filament_checked::model::hyper::{decodable_argument, STUTTER_TEXT};

use fsl_eval::hyper::StepLabel;
use fsl_eval::simulation::model::parse_reference;

/// The value `read` takes over `label` (FR-487): the step's operation text or
/// `stutter` for an operation, and for a receiver or an argument an option
/// that is none at the stutter, at a step with no receiver and at a step of
/// another operation, and otherwise holds the decoded text.
#[implements("FR-487-AC-4", "FR-487-AC-11")]
pub(crate) fn slot_value(read: &StepRead, label: &StepLabel<'_>) -> Result<Value, ()> {
    match (read, label) {
        (_, StepLabel::Ended) => Err(()),
        (StepRead::Operation { .. }, StepLabel::Stutter) => {
            Ok(Value::String(STUTTER_TEXT.to_owned()))
        }
        (StepRead::Operation { .. }, StepLabel::Operation(step)) => {
            Ok(Value::String(step.operation().to_owned()))
        }
        (StepRead::Receiver { object, .. }, label) => {
            let payload = ValueType::Reference(object.clone());
            let present = match label {
                StepLabel::Stutter | StepLabel::Ended => None,
                StepLabel::Operation(step) => match step.receiver() {
                    None => None,
                    Some(text) => Some(Value::Reference(parse_reference(text).ok_or(())?)),
                },
            };
            Ok(OptionValue::from_admitted(payload, present))
        }
        (StepRead::Argument(argument), label) => {
            let payload = argument.parameter_type().clone();
            let present = match label {
                StepLabel::Stutter | StepLabel::Ended => None,
                StepLabel::Operation(step) => {
                    if step.operation() != operation_text(argument.operation()).map_err(|_| ())? {
                        return Ok(OptionValue::from_admitted(payload, None));
                    }
                    let text = step.arguments().get(argument.index()).ok_or(())?;
                    Some(decode(text, &payload).ok_or(())?)
                }
            };
            Ok(OptionValue::from_admitted(payload, present))
        }
        (StepRead::Stutter, _) => Err(()),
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
#[ix_trace_rs::string_edge]
pub(super) fn decode(text: &str, value_type: &ValueType) -> Option<Value> {
    if !decodable_argument(value_type) {
        return None;
    }
    // The payload type of every option layer, outermost first; the text
    // of each is unwrapped on the way in and its value wrapped on the way out.
    let mut payloads: Vec<&ValueType> = Vec::new();
    let mut text = text;
    let mut value_type = value_type;
    let mut innermost = loop {
        let ValueType::Option(payload) = value_type else {
            break decode_scalar(text, value_type)?;
        };
        let inner = text
            .strip_prefix(r#"{"type":"option","value":"#)?
            .strip_suffix('}')?;
        if inner == "null" {
            break OptionValue::none((**payload).clone());
        }
        payloads.push(&**payload);
        text = inner;
        value_type = &**payload;
    };
    while let Some(payload) = payloads.pop() {
        innermost = OptionValue::present(payload.clone(), innermost).ok()?;
    }
    Some(innermost)
}

/// The value of the non-option type `value_type` that `text` writes, for
/// the scalar types [`decodable_argument`] admits.
fn decode_scalar(text: &str, value_type: &ValueType) -> Option<Value> {
    let value = match value_type {
        ValueType::Boolean => match text {
            r#"{"type":"boolean","value":true}"# => Value::Boolean(true),
            r#"{"type":"boolean","value":false}"# => Value::Boolean(false),
            _ => return None,
        },
        ValueType::Integer | ValueType::Int(_) => {
            let digits = text
                .strip_prefix(r#"{"type":"integer","value":""#)?
                .strip_suffix(r#""}"#)?;
            Value::Integer(Integer::from_str(digits).ok()?)
        }
        ValueType::String => {
            let literal = text
                .strip_prefix(r#"{"type":"text","value":"#)?
                .strip_suffix('}')?;
            Value::String(unquote(literal)?)
        }
        ValueType::Reference(_) => Value::Reference(parse_reference(text)?),
        _ => return None,
    };
    value_type.admits(&value).then_some(value)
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
