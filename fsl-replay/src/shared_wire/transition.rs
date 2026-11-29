// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-181's source transition identity
//! `{type, operation, receiver, arguments}`: a thin wrapper over
//! [`ModelTransition`], its one writer and its one strict reader.
//!
//! A [`ModelTransition`] holds a reference's object identity as its text. The
//! wire writes it as FSpec FR-181's `identity`, the lowercase hexadecimal of
//! that text's UTF-8 bytes, and the read restores the text.

use std::borrow::Cow;

use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;
use serde::de::{Deserialize, Deserializer, Error as _};
use serde::ser::{Error as _, Serialize, SerializeStruct, Serializer};
use serde_json::Value;

use super::{closed_object, member, unique_object, WireDefect, WireDefectKind};
use crate::written_operation::WrittenOperation;

const KIND: &str = "transition";

/// FSpec FR-181's spelling of an object identity.
#[implements("FR-267-AC-32", "FR-120-AC-40")]
fn identity_to_wire(identity: &str) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut written = String::with_capacity(identity.len().saturating_mul(2));
    for byte in identity.as_bytes() {
        written.push(char::from(HEX[usize::from(byte >> 4)]));
        written.push(char::from(HEX[usize::from(byte & 0x0f)]));
    }
    written
}

/// The object identity `written` spells; `None` for anything but non-empty,
/// even-length lowercase hexadecimal of UTF-8 bytes.
#[implements("FR-267-AC-32")]
pub(crate) fn identity_from_wire(written: &str) -> Option<String> {
    let nibble = |digit: u8| match digit {
        b'0'..=b'9' => Some(digit - b'0'),
        b'a'..=b'f' => Some(digit - b'a' + 10),
        _ => None,
    };
    let (pairs, rest) = written.as_bytes().as_chunks::<2>();
    if pairs.is_empty() || !rest.is_empty() {
        return None;
    }
    let bytes = pairs
        .iter()
        .map(|&[high, low]| Some((nibble(high)? << 4) | nibble(low)?))
        .collect::<Option<Vec<u8>>>()?;
    String::from_utf8(bytes).ok()
}

/// The `identity` string of `value`, when `value` is a typed reference.
fn reference_identity(value: &mut Value) -> Option<&mut String> {
    let object = value.as_object_mut()?;
    if object.get("type").and_then(Value::as_str) != Some("reference") {
        return None;
    }
    match object.get_mut("identity") {
        Some(Value::String(identity)) => Some(identity),
        _ => None,
    }
}

/// Spell the object identity of every reference in the typed value `value`,
/// nested ones included.
#[implements("FR-267-AC-32", "FR-120-AC-40")]
pub(crate) fn write_reference_identities(value: &mut Value) {
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        if let Some(identity) = reference_identity(value) {
            *identity = identity_to_wire(identity);
        }
        match value {
            Value::Object(object) => pending.extend(object.values_mut()),
            Value::Array(elements) => pending.extend(elements),
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
        }
    }
}

/// The inverse of [`write_reference_identities`] over the typed value at
/// `pointer`. An `identity` that is no string is left for the typed-value
/// check of the format that reads it.
///
/// # Errors
/// The pointer to an `identity` string outside FSpec FR-181's spelling.
#[implements("FR-267-AC-32")]
fn read_reference_identities(value: &mut Value, pointer: &str) -> Result<(), String> {
    let mut pending = vec![(pointer.to_owned(), value)];
    while let Some((at, value)) = pending.pop() {
        if let Some(identity) = reference_identity(value) {
            *identity = identity_from_wire(identity).ok_or_else(|| format!("{at}/identity"))?;
        }
        match value {
            Value::Object(object) => pending.extend(
                object
                    .iter_mut()
                    .map(|(name, member)| (format!("{at}/{name}"), member)),
            ),
            Value::Array(elements) => pending.extend(
                elements
                    .iter_mut()
                    .enumerate()
                    .map(|(index, element)| (format!("{at}/{index}"), element)),
            ),
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
        }
    }
    Ok(())
}

/// The members of a written transition: checked for shape, with no identity
/// text admitted yet.
pub(crate) struct TransitionMembers<'v> {
    /// The `operation` string, never empty.
    pub(crate) operation: &'v str,
    /// The receiver object, `None` for `null`.
    pub(crate) receiver: Option<&'v Value>,
    /// The arguments.
    pub(crate) arguments: &'v [Value],
}

/// A written source or model transition.
///
/// filament:canonical
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TransitionIdentity<'a>(Cow<'a, ModelTransition>);

impl<'a> TransitionIdentity<'a> {
    /// The identity's members.
    pub const MEMBERS: [&'static str; 4] = ["type", "operation", "receiver", "arguments"];

    /// The written form of `identity`.
    pub fn borrowed(identity: &'a ModelTransition) -> Self {
        Self(Cow::Borrowed(identity))
    }

    /// The written form of `identity`, held.
    pub fn owned(identity: ModelTransition) -> TransitionIdentity<'static> {
        TransitionIdentity(Cow::Owned(identity))
    }

    /// The model transition.
    pub fn into_model(self) -> ModelTransition {
        self.0.into_owned()
    }

    /// The transition `value` holds. The operation is one non-empty string,
    /// read by FR-120's reader rule; an object operation is refused. The receiver is
    /// null or an object and the arguments an array; a format that checks them
    /// against FSpec's `TypedValue` does so after this read.
    ///
    /// # Errors
    /// [`WireDefect`] naming the member at fault.
    pub fn read(value: &Value) -> Result<TransitionIdentity<'static>, WireDefect> {
        Self::read_within(value, quire_canonical::Limits::new(u64::MAX))
    }

    /// The shape of the written transition `value`, for a reader that admits
    /// the identity texts itself: the closed four members, `type`
    /// `transition`, a non-empty `operation` string, a `receiver` that is null
    /// or an object and an `arguments` array.
    ///
    /// # Errors
    /// [`WireDefect`] naming the member at fault.
    #[implements("FR-120-AC-39")]
    pub(crate) fn members(value: &Value) -> Result<TransitionMembers<'_>, WireDefect> {
        let refuse = |pointer: &str, kind| WireDefect::new(pointer, kind);
        let map = closed_object(value, &Self::MEMBERS, &[])?;
        // A `type` of any other spelling or JSON kind names no listed variant.
        match member(map, "type")?.as_str() {
            Some(KIND) => {}
            _ => return Err(refuse("/type", WireDefectKind::UnknownVariant)),
        }
        let operation = match member(map, "operation")?.as_str() {
            Some("") => return Err(refuse("/operation", WireDefectKind::Invalid)),
            Some(operation) => operation,
            None => return Err(refuse("/operation", WireDefectKind::WrongKind)),
        };
        let receiver = match member(map, "receiver")? {
            Value::Null => None,
            receiver @ Value::Object(_) => Some(receiver),
            _ => return Err(refuse("/receiver", WireDefectKind::WrongKind)),
        };
        let arguments = member(map, "arguments")?
            .as_array()
            .ok_or_else(|| refuse("/arguments", WireDefectKind::WrongKind))?;
        Ok(TransitionMembers {
            operation,
            receiver,
            arguments,
        })
    }

    /// [`Self::read`], admitting each identity text under `limits`.
    ///
    /// # Errors
    /// [`WireDefect`] naming the member at fault.
    #[implements("FR-120-AC-39", "FR-120-AC-40")]
    pub fn read_within(
        value: &Value,
        limits: quire_canonical::Limits,
    ) -> Result<TransitionIdentity<'static>, WireDefect> {
        let refuse = |pointer: &str, kind| WireDefect::new(pointer, kind);
        let members = Self::members(value)?;
        let operation = WrittenOperation::from_wire(members.operation.to_owned())
            .into_identity_text()
            .ok()
            .and_then(WrittenOperation::admit_identity_text)
            .ok_or_else(|| refuse("/operation", WireDefectKind::Invalid))?;
        let text = |value: &Value, pointer: &str| {
            let mut value = value.clone();
            read_reference_identities(&mut value, pointer)
                .map_err(|at| refuse(&at, WireDefectKind::Invalid))?;
            serde_json::to_string(&value).map_err(|_| refuse(pointer, WireDefectKind::Invalid))
        };
        let receiver = members
            .receiver
            .map(|receiver| text(receiver, "/receiver"))
            .transpose()?;
        let arguments = members
            .arguments
            .iter()
            .enumerate()
            .map(|(index, argument)| text(argument, &format!("/arguments/{index}")))
            .collect::<Result<Vec<_>, _>>()?;
        ModelTransition::new(operation, receiver, arguments, limits)
            .map(Self::owned)
            .map_err(|_| refuse("", WireDefectKind::Invalid))
    }
}

impl Serialize for TransitionIdentity<'_> {
    #[implements("FR-120-AC-40")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let value = |text: &str| {
            let mut value = serde_json::from_str::<Value>(text).map_err(S::Error::custom)?;
            write_reference_identities(&mut value);
            Ok(value)
        };
        let receiver = self.0.receiver().map(value).transpose()?;
        let arguments = self
            .0
            .arguments()
            .iter()
            .map(|argument| value(argument))
            .collect::<Result<Vec<_>, _>>()?;
        let mut object = serializer.serialize_struct("TransitionIdentity", 4)?;
        object.serialize_field("type", KIND)?;
        object.serialize_field("operation", &WrittenOperation::of(self.0.operation()))?;
        object.serialize_field("receiver", &receiver)?;
        object.serialize_field("arguments", &arguments)?;
        object.end()
    }
}

impl<'de> Deserialize<'de> for TransitionIdentity<'_> {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        Self::read(&unique_object(decoder)?).map_err(D::Error::custom)
    }
}

#[cfg(test)]
mod tests {
    use filament_semantic_value::model_transition::ModelTransition;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    use super::TransitionIdentity;
    use crate::shared_wire::{WireDefect, WireDefectKind};

    fn model(operation: &str) -> ModelTransition {
        ModelTransition::new(
            operation.to_owned(),
            None,
            Vec::new(),
            quire_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical identity")
    }

    fn written(operation: Value) -> Value {
        json!({"type": "transition", "operation": operation, "receiver": null, "arguments": []})
    }

    // The identity text and the written `operation`, by hand from FR-120. A
    // name that begins `ix://` is a name like any other.
    #[trace("TC-471", "FR-120-AC-39", "FR-120-AC-40")]
    #[test]
    fn a_transition_identity_reads_back_as_it_was_written() {
        for (identity, operation) in [
            (
                r#"{"node":"ix://a/b/C/d","package":"a/b"}"#,
                r#"{"node":"ix://a/b/C/d","package":"a/b"}"#,
            ),
            (r#""tick""#, "tick"),
            (r#""ix://a/b/C/d""#, "ix://a/b/C/d"),
        ] {
            let transition = model(identity);
            let wire =
                serde_json::to_value(TransitionIdentity::borrowed(&transition)).expect("writes");
            assert_eq!(wire, written(json!(operation)));
            let read = TransitionIdentity::read(&wire).expect("reads").into_model();
            assert_eq!(read.operation(), identity);
            assert_eq!(read, transition);
        }
    }

    /// A reference whose `identity` is `identity`.
    fn reference(identity: &str) -> Value {
        json!({"type": "reference", "identity": identity,
            "universe": {"package": "a/b", "path": ["C"], "ordinal": 0},
            "object_type": {"owner_effective_type": null,
                "original": {"package": "a/b", "node": "ix://a/b/C"}}})
    }

    fn with_references(receiver: &str, nested: &str) -> Value {
        json!({"type": "transition", "operation": "tick", "receiver": reference(receiver),
            "arguments": [{"type": "sequence", "elements": [reference(nested)]}]})
    }

    // FSpec FR-181's `identity` is lowercase hexadecimal UTF-8: `c` is 63 and
    // U+00E9 is c3a9.
    #[trace("TC-471", "FR-120-AC-40", "TC-1160", "FR-267-AC-32")]
    #[test]
    fn a_reference_identity_is_written_as_hex_and_reads_back_as_text() {
        let wire = with_references("63", "c3a9");
        let read = TransitionIdentity::read(&wire).expect("reads").into_model();
        let held = |text: &str| serde_json::from_str::<Value>(text).expect("canonical JSON");
        assert_eq!(held(read.receiver().expect("a receiver")), reference("c"));
        assert_eq!(
            held(&read.arguments()[0]),
            json!({"type": "sequence", "elements": [reference("\u{e9}")]})
        );
        assert_eq!(
            serde_json::to_value(TransitionIdentity::borrowed(&read)).expect("writes"),
            wire
        );
    }

    #[trace("TC-1160", "FR-267-AC-32")]
    #[test]
    fn a_reference_identity_outside_the_hex_spelling_is_refused_at_its_member() {
        // Empty, odd length, uppercase, not hexadecimal, not UTF-8.
        for spelling in ["", "6", "6A", "zz", "ff"] {
            for (value, pointer) in [
                (with_references(spelling, "63"), "/receiver/identity"),
                (
                    with_references("63", spelling),
                    "/arguments/0/elements/0/identity",
                ),
            ] {
                assert_eq!(
                    TransitionIdentity::read(&value).map(TransitionIdentity::into_model),
                    Err(WireDefect {
                        pointer: pointer.to_owned(),
                        kind: WireDefectKind::Invalid,
                    }),
                    "{value}"
                );
            }
        }
    }

    #[trace("TC-471", "FR-120-AC-39")]
    #[test]
    fn a_transition_identity_refuses_the_removed_object_operation() {
        for (value, pointer, kind) in [
            (
                written(json!({"name": "tick"})),
                "/operation",
                WireDefectKind::WrongKind,
            ),
            (
                written(json!(true)),
                "/operation",
                WireDefectKind::WrongKind,
            ),
            (written(json!("")), "/operation", WireDefectKind::Invalid),
            (
                written(json!(r#""""#)),
                "/operation",
                WireDefectKind::Invalid,
            ),
            (
                json!({"type": "transition", "operation": "tick", "receiver": 1,
                    "arguments": []}),
                "/receiver",
                WireDefectKind::WrongKind,
            ),
            (
                json!({"type": "other", "operation": "tick", "receiver": null,
                    "arguments": []}),
                "/type",
                WireDefectKind::UnknownVariant,
            ),
            (
                json!({"type": "transition", "operation": "tick", "receiver": null}),
                "/arguments",
                WireDefectKind::Missing,
            ),
        ] {
            assert_eq!(
                TransitionIdentity::read(&value).map(|read| read.into_model()),
                Err(WireDefect {
                    pointer: pointer.to_owned(),
                    kind,
                }),
                "{value}"
            );
        }
    }
}
