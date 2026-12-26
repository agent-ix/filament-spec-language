// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-487 "Evaluating a match conjunct": the value a conjunct's slot takes
//! from the step label of its trace variable.

use ix_trace_rs::implements;

use filament_checked::model::hyper::StepRead;
use filament_checked::model::hyper::{decodable_argument, STUTTER_TEXT};
use filament_exact::{Integer, OptionValue, Stop, Value, ValueType};

use crate::context::EvalContext;
use crate::hyper::StepLabel;
use crate::simulation::model::encode::parse_reference;
use crate::value::stop::into_stop;

#[cfg(test)]
thread_local! {
    static DECODE_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Why a label gives its read no value.
#[derive(Debug)]
pub(crate) enum SlotFailure {
    /// The label's text does not decode at the type the read declares.
    Undecodable,
    /// The kernel stopped the construction of the value; the stop is never a
    /// reading of the label.
    Stopped(Stop),
}

impl From<Stop> for SlotFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// The value `read` takes over `label` (FR-487): the step's operation text or
/// `stutter` for an operation, and for a receiver or an argument an option
/// that is none at the stutter, at a step with no receiver and at a step of
/// another operation, and otherwise holds the decoded text.
///
/// # Errors
///
/// [`SlotFailure::Undecodable`] when the label's text does not decode at the
/// declared type, and [`SlotFailure::Stopped`] when the kernel stops.
pub(crate) fn slot_value(
    read: &StepRead,
    label: &StepLabel<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Value, SlotFailure> {
    match (read, label) {
        (_, StepLabel::Ended) => Err(SlotFailure::Undecodable),
        (StepRead::Operation { .. }, StepLabel::Stutter) => {
            Ok(Value::string(STUTTER_TEXT, ctx.bounds(), ctx.builder())?)
        }
        (StepRead::Operation { .. }, StepLabel::Operation(step)) => Ok(Value::string(
            step.operation(),
            ctx.bounds(),
            ctx.builder(),
        )?),
        (StepRead::Receiver { object, .. }, label) => {
            let payload = ValueType::Reference(object.clone());
            let present = match label {
                StepLabel::Stutter | StepLabel::Ended => None,
                StepLabel::Operation(step) => match step.receiver() {
                    None => None,
                    Some(text) => Some(Value::Reference(
                        parse_reference(text, ctx.bounds(), ctx.builder())?
                            .ok_or(SlotFailure::Undecodable)?,
                    )),
                },
            };
            Ok(option_of(&payload, present, ctx)?)
        }
        (StepRead::Argument(argument), label) => {
            let payload = argument.parameter_type();
            let present = match label {
                StepLabel::Stutter | StepLabel::Ended => None,
                StepLabel::Operation(step) => {
                    if step.operation()
                        != operation_text(argument.operation())
                            .map_err(|_| SlotFailure::Undecodable)?
                    {
                        None
                    } else {
                        let text = step
                            .arguments()
                            .get(argument.index())
                            .ok_or(SlotFailure::Undecodable)?;
                        Some(decode(text, payload, ctx)?.ok_or(SlotFailure::Undecodable)?)
                    }
                }
            };
            Ok(option_of(payload, present, ctx)?)
        }
        (StepRead::Stutter, _) => Err(SlotFailure::Undecodable),
    }
}

/// The option of payload type `payload` holding `present`, or none.
fn option_of(
    payload: &ValueType,
    present: Option<Value>,
    ctx: &EvalContext<'_>,
) -> Result<Value, Stop> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let payload = payload.checked_copy(bounds, storage)?;
    into_stop(OptionValue::construct_admitted(
        payload, present, bounds, storage,
    ))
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

/// A text that does not construct a value is `None`; any other stop is the
/// kernel's and ends the decoding.
fn decoded<T>(result: Result<T, Stop>) -> Result<Option<T>, Stop> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Semantic(_)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// The value of declared type `value_type` that `text` writes in FR-181's
/// typed canonical form, for the types [`decodable_argument`] admits. Any
/// other type has no decoding, and `None` stands for it as for a malformed text.
/// `#[string_edge]`: reads the canonical text the model's own encoder wrote.
///
/// # Errors
///
/// The kernel stop of a limit, a storage bound or a cancellation, which is
/// never read as a text that does not decode.
#[ix_trace_rs::string_edge]
#[implements("FR-356-AC-11")]
pub(crate) fn decode(
    text: &str,
    value_type: &ValueType,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, Stop> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    if !decodable_argument(value_type) {
        return Ok(None);
    }
    // The payload type of every option layer, outermost first; the text
    // of each is unwrapped on the way in and its value wrapped on the way out.
    let mut payloads: Vec<&ValueType> = Vec::new();
    let mut text = text;
    let mut value_type = value_type;
    let mut innermost = loop {
        #[cfg(test)]
        DECODE_VISITS.with(|visits| visits.set(visits.get() + 1));
        bounds.poll()?;
        let ValueType::Option(payload) = value_type else {
            let Some(leaf) = decode_scalar(text, value_type, ctx)? else {
                return Ok(None);
            };
            break leaf;
        };
        let Some(inner) = text
            .strip_prefix(r#"{"type":"option","value":"#)
            .and_then(|rest| rest.strip_suffix('}'))
        else {
            return Ok(None);
        };
        if inner == "null" {
            let payload = payload.checked_copy(bounds, storage)?;
            break into_stop(OptionValue::construct_admitted(
                payload, None, bounds, storage,
            ))?;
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
        let payload = payload.checked_copy(bounds, storage)?;
        let present = into_stop(OptionValue::construct(
            payload,
            Some(innermost),
            bounds,
            storage,
        ));
        let Some(wrapped) = decoded(present)? else {
            return Ok(None);
        };
        innermost = wrapped;
    }
    while let Some(payload) = payloads.pop() {
        bounds.poll()?;
        let payload = payload.checked_copy(bounds, storage)?;
        innermost = into_stop(OptionValue::construct_admitted(
            payload,
            Some(innermost),
            bounds,
            storage,
        ))?;
    }
    Ok(Some(innermost))
}

/// The value of the non-option type `value_type` that `text` writes, for
/// the scalar types [`decodable_argument`] admits.
fn decode_scalar(
    text: &str,
    value_type: &ValueType,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, Stop> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let value = match value_type {
        ValueType::Boolean => match text {
            r#"{"type":"boolean","value":true}"# => Value::Boolean(true),
            r#"{"type":"boolean","value":false}"# => Value::Boolean(false),
            _ => return Ok(None),
        },
        ValueType::Integer | ValueType::Int(_) => {
            let Some(digits) = text
                .strip_prefix(r#"{"type":"integer","value":""#)
                .and_then(|rest| rest.strip_suffix(r#""}"#))
            else {
                return Ok(None);
            };
            match decoded(Integer::parse_canonical(digits, bounds, storage))? {
                Some(integer) => Value::Integer(integer),
                None => return Ok(None),
            }
        }
        ValueType::String => {
            let Some(literal) = text
                .strip_prefix(r#"{"type":"text","value":"#)
                .and_then(|rest| rest.strip_suffix('}'))
            else {
                return Ok(None);
            };
            match unquote(literal) {
                Some(string) => Value::string(&string, bounds, storage)?,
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

#[cfg(test)]
mod tests {
    use super::{decodable_argument, decode, decode_scalar, decoded};
    use crate::context::{EvalContext, StorageSettings};
    use filament_eval::StorageLimits;
    use filament_exact::{
        Bounds, Cancel, Integer, IntegerInterval, ObjectId, ObjectReference, OptionValue, Value,
        ValueLimits, ValueType,
    };
    use ix_trace_rs::trace;

    use crate::value::stop::into_stop;

    /// Run `body` over a route root whose value and storage bounds admit the
    /// deepest fixture.
    fn with_context<R>(body: impl FnOnce(&EvalContext<'_>) -> R) -> R {
        let bounds = Bounds::new(
            ValueLimits {
                value_occurrences: 10_000_000,
                ..crate::test_support::value_limits()
            },
            Cancel::new(),
        );
        let ctx = EvalContext::route_root(
            &bounds,
            StorageLimits {
                pending_bytes: 1 << 30,
                builder_bytes: 1 << 30,
            },
            StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        body(&ctx)
    }

    fn option_type(inner: ValueType, ctx: &EvalContext<'_>) -> ValueType {
        ValueType::option(inner, ctx.bounds(), ctx.builder()).expect("an option type is admitted")
    }

    fn decode_ok(text: &str, value_type: &ValueType, ctx: &EvalContext<'_>) -> Option<Value> {
        decode(text, value_type, ctx).expect("the kernel does not stop")
    }

    /// A malformed scalar is reached after peeling every wrapper.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_step_value_decode_deep() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                with_context(|ctx| {
                    let depth = 100_000;
                    let value_type =
                        (0..depth).fold(ValueType::Boolean, |inner, _| option_type(inner, ctx));
                    let text = format!(
                        "{}invalid{}",
                        r#"{"type":"option","value":"#.repeat(depth),
                        "}".repeat(depth)
                    );
                    super::DECODE_VISITS.with(|visits| visits.set(0));
                    assert!(decode_ok(&text, &value_type, ctx).is_none());
                    super::DECODE_VISITS.with(|visits| assert_eq!(visits.get(), depth + 1));
                });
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
                with_context(|ctx| {
                    let depth = 100_000;
                    let value_type =
                        (0..depth).fold(ValueType::Boolean, |inner, _| option_type(inner, ctx));
                    let text = format!(
                        "{}{}{}",
                        r#"{"type":"option","value":"#.repeat(depth),
                        r#"{"type":"boolean","value":true}"#,
                        "}".repeat(depth)
                    );
                    let decoded =
                        decode_ok(&text, &value_type, ctx).expect("every option is present");
                    let mut at = &decoded;
                    let mut layers = 0;
                    while let Value::Option(option) = at {
                        layers += 1;
                        at = option.payload().expect("present payload");
                    }
                    assert_eq!(layers, depth);
                    assert!(matches!(at, Value::Boolean(true)));
                });
            })
            .expect("small stack thread")
            .join()
            .expect("the result rebuilds without recursion");
    }

    /// A cancellation during decoding is the kernel's stop, never a text that
    /// does not decode.
    #[test]
    fn a_cancelled_decode_is_a_stop_not_a_malformed_text() {
        let cancel = Cancel::new();
        let bounds = Bounds::new(crate::test_support::value_limits(), cancel.clone());
        let ctx = EvalContext::route_root(
            &bounds,
            StorageLimits {
                pending_bytes: 1 << 20,
                builder_bytes: 1 << 20,
            },
            StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        cancel.cancel(filament_exact::CancelCause::Requested);
        let outcome = decode(
            r#"{"type":"boolean","value":true}"#,
            &ValueType::Boolean,
            &ctx,
        );
        assert!(
            matches!(outcome, Err(filament_exact::Stop::Cancelled { .. })),
            "{outcome:?}"
        );
    }

    /// The recursive body [`decode`] replaces, kept as its oracle.
    fn decode_recursive(
        text: &str,
        value_type: &ValueType,
        ctx: &EvalContext<'_>,
    ) -> Option<Value> {
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        if !decodable_argument(value_type) {
            return None;
        }
        if let ValueType::Option(payload) = value_type {
            let inner = text
                .strip_prefix(r#"{"type":"option","value":"#)?
                .strip_suffix('}')?;
            let payload_type = payload.checked_copy(bounds, storage).expect("type copies");
            if inner == "null" {
                return Some(
                    into_stop(OptionValue::construct_admitted(
                        payload_type,
                        None,
                        bounds,
                        storage,
                    ))
                    .expect("none is admitted"),
                );
            }
            let value = decode_recursive(inner, payload, ctx)?;
            return decoded(into_stop(OptionValue::construct(
                payload_type,
                Some(value),
                bounds,
                storage,
            )))
            .expect("the kernel does not stop");
        }
        decode_scalar(text, value_type, ctx).expect("the kernel does not stop")
    }

    /// The option layers are peeled and rebuilt in a loop with the same
    /// result as the recursive body, for present values, a none at any
    /// layer, scalar leaves of each decodable type, and malformed texts.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn decoding_matches_the_recursive_body() {
        with_context(|ctx| {
            let (bounds, storage) = (ctx.bounds(), ctx.builder());
            let bounded = ValueType::Int(
                IntegerInterval::construct(
                    Integer::from(-2_i64),
                    Integer::from(2_i64),
                    bounds,
                    storage,
                )
                .expect("ordered bounds"),
            );
            let reference = ObjectReference::construct(
                crate::test_ids::universe_id([1]),
                crate::test_ids::effective_id([2]),
                ObjectId::construct("object".to_owned(), bounds, storage).expect("object key"),
                bounds,
                storage,
            )
            .expect("a reference");
            let reference_text =
                crate::simulation::model::encode::reference_canonical_text(&reference)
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
                    bounded.checked_copy(bounds, storage).expect("type copies"),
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
                    let mut value_type = leaf.checked_copy(bounds, storage).expect("type copies");
                    for _ in 0..depth {
                        value_type = option_type(value_type, ctx);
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
                        let expected = decode_recursive(&text, &value_type, ctx);
                        decoded += usize::from(expected.is_some());
                        assert_eq!(
                            format!("{:?}", decode_ok(&text, &value_type, ctx)),
                            format!("{expected:?}"),
                            "{text}"
                        );
                        let cut = &text[..text.len() - 1];
                        assert_eq!(
                            format!("{:?}", decode_ok(cut, &value_type, ctx)),
                            format!("{:?}", decode_recursive(cut, &value_type, ctx))
                        );
                    }
                }
            }
            assert!(decoded > 1000, "the cases decode: {decoded}");
        });
    }
}
