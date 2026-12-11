// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-487 "Evaluating a match conjunct": the value a conjunct's slot takes
//! from the step label of its trace variable.

use ix_trace_rs::implements;
use std::str::FromStr;

use filament_checked::model::hyper::StepRead;
use filament_checked::model::hyper::{decodable_argument, STUTTER_TEXT};
use filament_exact::{Integer, OptionValue, Value, ValueType};

use crate::hyper::StepLabel;
use crate::simulation::model::encode::parse_reference;

#[cfg(test)]
thread_local! {
    static DECODE_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Why a label gives its read no value: the label's text does not decode at
/// the type the read declares.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Undecodable;

/// The value `read` takes over `label` (FR-487): the step's operation text or
/// `stutter` for an operation, and for a receiver or an argument an option
/// that is none at the stutter, at a step with no receiver and at a step of
/// another operation, and otherwise holds the decoded text.
pub(crate) fn slot_value(read: &StepRead, label: &StepLabel<'_>) -> Result<Value, Undecodable> {
    match (read, label) {
        (_, StepLabel::Ended) => Err(Undecodable),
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
                    Some(text) => Some(Value::Reference(parse_reference(text).ok_or(Undecodable)?)),
                },
            };
            Ok(OptionValue::from_admitted(payload, present))
        }
        (StepRead::Argument(argument), label) => {
            let payload = argument.parameter_type().clone();
            let present = match label {
                StepLabel::Stutter | StepLabel::Ended => None,
                StepLabel::Operation(step) => {
                    if step.operation()
                        != operation_text(argument.operation()).map_err(|_| Undecodable)?
                    {
                        None
                    } else {
                        let text = step.arguments().get(argument.index()).ok_or(Undecodable)?;
                        Some(decode(text, &payload).ok_or(Undecodable)?)
                    }
                }
            };
            Ok(OptionValue::from_admitted(payload, present))
        }
        (StepRead::Stutter, _) => Err(Undecodable),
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
#[implements("FR-356-AC-11")]
pub(crate) fn decode(text: &str, value_type: &ValueType) -> Option<Value> {
    if !decodable_argument(value_type) {
        return None;
    }
    // The payload type of every option layer, outermost first; the text
    // of each is unwrapped on the way in and its value wrapped on the way out.
    let mut payloads: Vec<&ValueType> = Vec::new();
    let mut text = text;
    let mut value_type = value_type;
    let mut innermost = loop {
        #[cfg(test)]
        DECODE_VISITS.with(|visits| visits.set(visits.get() + 1));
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
    // Admit the decoded leaf (or the innermost none) once. Each remaining
    // payload type is the enclosing Option suffix of this same declared
    // chain, so wrapping it preserves admission without comparing that
    // entire suffix again at every layer.
    if let Some(payload) = payloads.pop() {
        innermost = OptionValue::present(payload.clone(), innermost).ok()?;
    }
    while let Some(payload) = payloads.pop() {
        innermost = OptionValue::from_admitted(payload.clone(), Some(innermost));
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

#[cfg(test)]
mod tests {
    use super::{decodable_argument, decode, decode_scalar, OptionValue, Value, ValueType};
    use filament_exact::{Integer, IntegerInterval, ObjectId, ObjectReference};
    use ix_trace_rs::trace;

    /// A malformed scalar is reached after peeling every wrapper.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_step_value_decode_deep() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let depth = 100_000;
                let value_type =
                    (0..depth).fold(ValueType::Boolean, |inner, _| ValueType::option(inner));
                let text = format!(
                    "{}invalid{}",
                    r#"{"type":"option","value":"#.repeat(depth),
                    "}".repeat(depth)
                );
                super::DECODE_VISITS.with(|visits| visits.set(0));
                assert!(decode(&text, &value_type).is_none());
                super::DECODE_VISITS.with(|visits| assert_eq!(visits.get(), depth + 1));
            })
            .expect("small stack thread")
            .join()
            .expect("full descent completes");
    }

    /// Present values rebuild every wrapper after admitting the decoded leaf.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_step_value_decode_present_deep() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let depth = 100_000;
                let value_type =
                    (0..depth).fold(ValueType::Boolean, |inner, _| ValueType::option(inner));
                let text = format!(
                    "{}{}{}",
                    r#"{"type":"option","value":"#.repeat(depth),
                    r#"{"type":"boolean","value":true}"#,
                    "}".repeat(depth)
                );
                let decoded = decode(&text, &value_type).expect("every option is present");
                let mut at = &decoded;
                let mut layers = 0;
                while let Value::Option(option) = at {
                    layers += 1;
                    at = option.payload().expect("present payload");
                }
                assert_eq!(layers, depth);
                assert!(matches!(at, Value::Boolean(true)));
            })
            .expect("small stack thread")
            .join()
            .expect("the result rebuilds without recursion");
    }

    /// The recursive body [`decode`] replaces, kept as its oracle.
    fn decode_recursive(text: &str, value_type: &ValueType) -> Option<Value> {
        if !decodable_argument(value_type) {
            return None;
        }
        if let ValueType::Option(payload) = value_type {
            let inner = text
                .strip_prefix(r#"{"type":"option","value":"#)?
                .strip_suffix('}')?;
            if inner == "null" {
                return Some(OptionValue::none((**payload).clone()));
            }
            let value = decode_recursive(inner, payload)?;
            return OptionValue::present((**payload).clone(), value).ok();
        }
        decode_scalar(text, value_type)
    }

    /// The option layers are peeled and rebuilt in a loop with the same
    /// result as the recursive body, for present values, a none at any
    /// layer, scalar leaves of each decodable type, and malformed texts.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn decoding_matches_the_recursive_body() {
        let bounded = ValueType::Int(
            IntegerInterval::new(Integer::from(-2_i64), Integer::from(2_i64))
                .expect("ordered bounds"),
        );
        let reference = ObjectReference::new(
            crate::test_ids::universe_id([1]),
            crate::test_ids::effective_id([2]),
            ObjectId::new("object").expect("object key"),
        );
        let reference_text = crate::simulation::model::encode::reference_canonical_text(&reference)
            .expect("canonical reference");
        let leaves = [
            (
                ValueType::Boolean,
                r#"{"type":"boolean","value":true}"#.to_owned(),
            ),
            (
                ValueType::Integer,
                r#"{"type":"integer","value":"-12"}"#.to_owned(),
            ),
            (
                ValueType::String,
                r#"{"type":"text","value":"a\"b"}"#.to_owned(),
            ),
            (
                ValueType::Boolean,
                r#"{"type":"integer","value":"1"}"#.to_owned(),
            ),
            (
                bounded.clone(),
                r#"{"type":"integer","value":"2"}"#.to_owned(),
            ),
            (bounded, r#"{"type":"integer","value":"3"}"#.to_owned()),
            (
                ValueType::Reference(reference.object_type().clone()),
                reference_text.clone(),
            ),
            (
                ValueType::Reference(crate::test_ids::effective_id([3])),
                reference_text,
            ),
        ];
        let mut decoded = 0;
        for depth in 0..40 {
            for (leaf, leaf_text) in &leaves {
                let mut value_type = leaf.clone();
                for _ in 0..depth {
                    value_type = ValueType::option(value_type);
                }
                // The leaf's text, or a none at each layer, under `depth`
                // option wrappers; then the same text cut short.
                let mut texts = vec![(*leaf_text).to_owned()];
                texts.extend((0..depth).map(|_| "null".to_owned()));
                for (at, inner) in texts.into_iter().enumerate() {
                    let layers = if at == 0 { depth } else { at };
                    let mut text = inner;
                    for _ in 0..layers {
                        text = format!(r#"{{"type":"option","value":{text}}}"#);
                    }
                    let expected = decode_recursive(&text, &value_type);
                    decoded += usize::from(expected.is_some());
                    assert_eq!(
                        format!("{:?}", decode(&text, &value_type)),
                        format!("{expected:?}"),
                        "{text}"
                    );
                    let cut = &text[..text.len() - 1];
                    assert_eq!(
                        format!("{:?}", decode(cut, &value_type)),
                        format!("{:?}", decode_recursive(cut, &value_type))
                    );
                }
            }
        }
        assert!(decoded > 1000, "the cases decode: {decoded}");
    }
}
