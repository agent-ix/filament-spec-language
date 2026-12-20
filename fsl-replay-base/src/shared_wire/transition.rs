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

/// Failure to encode a source transition's canonical wire identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("the counterexample's source transition has no wire spelling")]
pub struct TaskSourceTransitionWireError;

/// Encode a source transition with FR-120's one canonical writer.
#[implements("FR-120-AC-40")]
pub fn task_source_transition_wire(
    identity: &ModelTransition,
) -> Result<Value, TaskSourceTransitionWireError> {
    serde_json::to_value(TransitionIdentity::borrowed(identity))
        .map_err(|_| TaskSourceTransitionWireError)
}

/// The digits of FSpec FR-181's `identity` for the object identity `identity`,
/// `None` for an empty identity, which has no spelling. The one writer of the
/// spelling; a budgeted caller admits `2 * identity.len()` bytes before
/// taking them.
#[implements("FR-267-AC-32")]
pub(crate) fn identity_digits(identity: &str) -> Option<impl Iterator<Item = char> + '_> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    (!identity.is_empty()).then(|| {
        identity.bytes().flat_map(|byte| {
            [
                char::from(HEX[usize::from(byte >> 4)]),
                char::from(HEX[usize::from(byte & 0x0f)]),
            ]
        })
    })
}

/// The octets `written` spells, `None` for anything but non-empty, even-length
/// lowercase hexadecimal. The one reader of the spelling; whether the octets
/// are UTF-8 is the caller's check.
#[implements("FR-267-AC-32")]
#[doc(hidden)]
pub fn identity_octets(written: &str) -> Option<impl Iterator<Item = u8> + '_> {
    let nibble = |digit: u8| match digit {
        b'0'..=b'9' => digit - b'0',
        _ => digit - b'a' + 10,
    };
    let (pairs, rest) = written.as_bytes().as_chunks::<2>();
    let spelled = !pairs.is_empty()
        && rest.is_empty()
        && written
            .bytes()
            .all(|digit| matches!(digit, b'0'..=b'9' | b'a'..=b'f'));
    spelled.then(|| {
        pairs
            .iter()
            .map(move |&[high, low]| (nibble(high) << 4) | nibble(low))
    })
}

/// The object identity `written` spells; `None` outside FSpec FR-181's
/// spelling of UTF-8 bytes.
#[implements("FR-267-AC-32")]
#[doc(hidden)]
pub fn identity_from_wire(written: &str) -> Option<String> {
    String::from_utf8(identity_octets(written)?.collect()).ok()
}

/// The canonical byte ceiling for the sort keys of a held typed value of
/// `held_bytes` JSON bytes whose identities are about to be written as
/// hexadecimal: an identity's spelling has two digits for each of its octets,
/// so no item of the written value exceeds twice the held text.
fn written_ceiling(held_bytes: usize) -> Option<filament_canonical::Limits> {
    let held = u64::try_from(held_bytes).ok()?;
    Some(filament_canonical::Limits::new(held.saturating_mul(2)))
}

/// Why a typed value cannot be respelled: each variant carries the JSON
/// pointer of the member at fault, which displays as that pointer.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub(crate) enum RespellRefusal {
    /// A reference whose `identity` has no spelling.
    #[error("{pointer}")]
    Identity {
        /// The pointer to the `identity`.
        pointer: String,
    },
    /// A collection with an item whose canonical bytes exceed the limits.
    #[error("{pointer}")]
    Collection {
        /// The pointer to the collection.
        pointer: String,
    },
    /// The walk left no value.
    #[error("{pointer}")]
    Walk {
        /// The pointer the walk started at.
        pointer: String,
    },
}

impl RespellRefusal {
    /// The pointer to the member at fault.
    pub(crate) fn pointer(&self) -> &str {
        match self {
            Self::Identity { pointer } | Self::Collection { pointer } | Self::Walk { pointer } => {
                pointer
            }
        }
    }

    /// The pointer, owned.
    pub(crate) fn into_pointer(self) -> String {
        match self {
            Self::Identity { pointer } | Self::Collection { pointer } | Self::Walk { pointer } => {
                pointer
            }
        }
    }
}

/// Respell the identity of every reference in the typed value at `pointer`,
/// nested ones included, with `spell`. A set, bag or map holding such a
/// reference is then put back into FSpec FR-181's order, by the JCS bytes of
/// the spelling it now holds, each encoded under `limits`. An `identity` that
/// is no string is left for the
/// typed-value check of the format that reads it. Returns whether `value`
/// holds a respelled reference.
///
/// # Errors
/// The pointer to an `identity` that `spell` refuses, or to a collection with
/// an item whose canonical bytes exceed `limits`.
#[implements("FR-267-AC-32")]
fn respell_references(
    value: &mut Value,
    pointer: &str,
    spell: &impl Fn(&str) -> Option<String>,
    limits: filament_canonical::Limits,
) -> Result<bool, RespellRefusal> {
    /// A container waiting for its children, which the walk has taken out of
    /// it onto the task stack so no call recurses.
    enum Shape {
        Object(Vec<String>),
        Array(usize),
    }
    /// Each task names its place by an index into `paths`, a node's parent
    /// and its own segment, so a deep value holds one short segment per level
    /// and not a pointer as long as its depth; the pointer is spelled only for
    /// an error.
    enum Task {
        Enter(Value, usize),
        Finish(Shape, bool, usize),
    }
    fn spelled(paths: &[(usize, String)], mut at: usize) -> String {
        let mut segments = Vec::new();
        loop {
            segments.push(paths[at].1.as_str());
            if at == 0 {
                break;
            }
            at = paths[at].0;
        }
        segments.iter().rev().copied().collect()
    }
    let mut paths: Vec<(usize, String)> = vec![(0, pointer.to_owned())];
    let mut tasks = vec![Task::Enter(std::mem::take(value), 0)];
    let mut results: Vec<(Value, bool)> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Enter(mut value, place) => {
                let mut respelled = false;
                if let Some(object) = value.as_object_mut() {
                    if reference_kind(object.get("type").and_then(Value::as_str)) {
                        if let Some(Value::String(identity)) = object.get_mut("identity") {
                            *identity =
                                spell(identity).ok_or_else(|| RespellRefusal::Identity {
                                    pointer: format!("{}/identity", spelled(&paths, place)),
                                })?;
                            respelled = true;
                        }
                    }
                }
                match value {
                    Value::Object(object) => {
                        let (names, members): (Vec<String>, Vec<Value>) =
                            object.into_iter().unzip();
                        let children: Vec<Task> = names
                            .iter()
                            .zip(members)
                            .map(|(name, member)| {
                                paths.push((place, format!("/{name}")));
                                Task::Enter(member, paths.len() - 1)
                            })
                            .collect();
                        tasks.push(Task::Finish(Shape::Object(names), respelled, place));
                        tasks.extend(children.into_iter().rev());
                    }
                    Value::Array(elements) => {
                        let count = elements.len();
                        let children: Vec<Task> = elements
                            .into_iter()
                            .enumerate()
                            .map(|(index, element)| {
                                paths.push((place, format!("/{index}")));
                                Task::Enter(element, paths.len() - 1)
                            })
                            .collect();
                        tasks.push(Task::Finish(Shape::Array(count), respelled, place));
                        tasks.extend(children.into_iter().rev());
                    }
                    scalar @ (Value::Null
                    | Value::Bool(_)
                    | Value::Number(_)
                    | Value::String(_)) => {
                        results.push((scalar, respelled));
                    }
                }
            }
            Task::Finish(shape, mut respelled, place) => {
                let count = match &shape {
                    Shape::Object(names) => names.len(),
                    Shape::Array(count) => *count,
                };
                let at = results.len().saturating_sub(count);
                let children = results.split_off(at);
                respelled |= children.iter().any(|(_, respelled)| *respelled);
                let mut value = match shape {
                    Shape::Object(names) => Value::Object(
                        names
                            .into_iter()
                            .zip(children.into_iter().map(|(child, _)| child))
                            .collect(),
                    ),
                    Shape::Array(_) => {
                        Value::Array(children.into_iter().map(|(child, _)| child).collect())
                    }
                };
                if respelled {
                    let sorted = respelled_collection(value.get("type").and_then(Value::as_str));
                    if let Some((member, key)) = sorted {
                        if let Some(Value::Array(items)) = value.get_mut(member) {
                            sort_by_bytes(items, key, limits).ok_or_else(|| {
                                RespellRefusal::Collection {
                                    pointer: spelled(&paths, place),
                                }
                            })?;
                        }
                    }
                }
                results.push((value, respelled));
            }
        }
    }
    let (rebuilt, respelled) = results.pop().ok_or_else(|| RespellRefusal::Walk {
        pointer: pointer.to_owned(),
    })?;
    *value = rebuilt;
    Ok(respelled)
}

/// Sort `items` by the JCS bytes of each item, or of its `key` member; `None`
/// for an item with no canonical bytes within `limits`.
#[implements("FR-267-AC-32")]
fn sort_by_bytes(
    items: &mut Vec<Value>,
    key: Option<&str>,
    limits: filament_canonical::Limits,
) -> Option<()> {
    let mut keyed = items
        .drain(..)
        .map(|item| {
            let sorted = key.map_or(Some(&item), |key| item.get(key))?;
            let bytes = filament_canonical::to_vec(sorted, limits).ok()?;
            Some((bytes, item))
        })
        .collect::<Option<Vec<_>>>()?;
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    items.extend(keyed.into_iter().map(|(_, item)| item));
    Some(())
}

/// Put the held typed value `value`, at `pointer`, into its wire form.
///
/// # Errors
/// [`WireDefect`] at a reference whose identity has no spelling.
#[implements("FR-267-AC-32")]
pub(crate) fn write_reference_identities(
    value: &mut Value,
    pointer: &str,
) -> Result<(), WireDefect> {
    let refuse = || WireDefect::new(pointer, WireDefectKind::Invalid);
    let held = serde_json::to_string(value).map_err(|_| refuse())?;
    let limits = written_ceiling(held.len()).ok_or_else(refuse)?;
    spell_identities(value, pointer, limits)
}

/// [`write_reference_identities`], with the sort keys encoded under `limits`.
#[implements("FR-267-AC-32")]
fn spell_identities(
    value: &mut Value,
    pointer: &str,
    limits: filament_canonical::Limits,
) -> Result<(), WireDefect> {
    let spell =
        |identity: &str| -> Option<String> { identity_digits(identity).map(Iterator::collect) };
    respell_references(value, pointer, &spell, limits)
        .map(|_| ())
        .map_err(|refusal| WireDefect::new(refusal.into_pointer(), WireDefectKind::Invalid))
}

/// Check an FR-181 value of a supplied protocol identity. Object identities
/// remain text until the replay compares them to re-executed references.
#[doc(hidden)]
#[implements("FR-941-AC-10")]
pub fn validate_protocol_value(value: &Value, pointer: &str) -> Result<(), WireDefect> {
    typed::walk(value, pointer, typed::Domain::Protocol)
}

/// The wire form of the protocol transition identity `transition`: the
/// engine's identity with each object reference written as FSpec FR-181's
/// typed reference. `None` for an identity with no spelling.
#[implements("FR-286-AC-41")]
pub fn protocol_transition_wire(
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
) -> Option<Value> {
    let mut written = fsl_eval::simulation::protocol::transition_json(transition)?;
    write_reference_identities(&mut written, "").ok()?;
    Some(written)
}

/// The wire form of the send record `record`, written as
/// [`protocol_transition_wire`] writes a transition identity.
#[implements("FR-286-AC-41")]
pub fn protocol_send_record_wire(
    record: &fsl_eval::simulation::protocol::SendRecord,
) -> Option<Value> {
    let mut written = fsl_eval::simulation::protocol::send_record_json(record)?;
    write_reference_identities(&mut written, "").ok()?;
    Some(written)
}

/// FSpec FR-181's wire form of the typed value held as the canonical text
/// `text`, which holds each object identity as its text.
///
/// # Errors
/// [`WireDefect`] for a text that is no JSON, or an identity with no spelling.
#[implements("FR-267-AC-32")]
pub fn typed_value_wire(text: &str) -> Result<Value, WireDefect> {
    let refuse = || WireDefect::new("", WireDefectKind::Invalid);
    let mut value = serde_json::from_str(text).map_err(|_| refuse())?;
    let limits = written_ceiling(text.len()).ok_or_else(refuse)?;
    spell_identities(&mut value, "", limits)?;
    Ok(value)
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

    /// Borrow the original model transition without copying its payload.
    pub(crate) fn model(&self) -> &ModelTransition {
        self.0.as_ref()
    }

    /// The model transition.
    pub fn into_model(self) -> ModelTransition {
        self.0.into_owned()
    }

    /// The held operation, receiver and argument payload, including argument
    /// storage, measured without cloning or serializing the identity.
    #[implements("FR-069-AC-4", "FR-226-AC-6")]
    pub(crate) fn retained_payload_bytes(&self) -> u128 {
        let transition = self.0.as_ref();
        transition.arguments().iter().fold(
            u128::try_from(transition.operation().len())
                .unwrap_or(u128::MAX)
                .saturating_add(
                    u128::try_from(transition.receiver().map_or(0, str::len)).unwrap_or(u128::MAX),
                ),
            |bytes, argument| {
                bytes
                    .saturating_add(
                        u128::try_from(std::mem::size_of::<String>()).unwrap_or(u128::MAX),
                    )
                    .saturating_add(u128::try_from(argument.len()).unwrap_or(u128::MAX))
            },
        )
    }

    /// The transition `value` holds. The operation is one non-empty string,
    /// read by FR-120's reader rule; an object operation is refused. The receiver is
    /// null or an object and the arguments an array; a format that checks them
    /// against FSpec's `TypedValue` does so after this read.
    ///
    /// # Errors
    /// [`WireDefect`] naming the member at fault.
    pub fn read(value: &Value) -> Result<TransitionIdentity<'static>, WireDefect> {
        Self::read_within(value, filament_canonical::Limits::new(u64::MAX), false)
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

    /// Read a certificate source arm. Only a direct argument may be a Clock place.
    ///
    /// # Errors
    /// Returns the first malformed identity or argument member.
    #[implements("FSpec-FR-418-AC-23")]
    pub fn read_source_within(
        value: &Value,
        limits: filament_canonical::Limits,
    ) -> Result<TransitionIdentity<'static>, WireDefect> {
        let identity = Self::read_within(value, limits, false)?;
        typed::members(value, typed::source::argument)?;
        Ok(identity)
    }

    /// [`Self::read`], admitting each identity text under `limits`. With
    /// `typed`, the receiver and each argument must also be one of FSpec
    /// FR-181's `TypedValue` shapes, refused at the member with the reason
    /// that names the offence.
    ///
    /// # Errors
    /// [`WireDefect`] naming the member at fault.
    #[implements("FR-120-AC-39", "FR-120-AC-40")]
    pub fn read_within(
        value: &Value,
        limits: filament_canonical::Limits,
        typed: bool,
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
            respell_references(&mut value, pointer, &identity_from_wire, limits)
                .map_err(|refusal| refuse(refusal.pointer(), WireDefectKind::Invalid))?;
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
        let identity = ModelTransition::new(operation, receiver, arguments, limits)
            .map(Self::owned)
            .map_err(|_| refuse("", WireDefectKind::Invalid))?;
        if typed {
            typed::members(value, typed::typed_value)?;
        }
        Ok(identity)
    }
}

impl Serialize for TransitionIdentity<'_> {
    #[implements("FR-120-AC-40")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let value = |text: &str| typed_value_wire(text).map_err(S::Error::custom);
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

/// FSpec FR-181's `TypedValue` shape check of a transition's receiver and
/// arguments: the one definition, read by every format that checks a source
/// transition's members, whichever side of the checker boundary it is on.
pub(crate) mod typed {
    use ix_trace_rs::implements;
    use serde_json::{Map, Value};

    use crate::shared_wire::{WireDefect, WireDefectKind};

    const MAX_COUNT: u64 = 9_007_199_254_740_991;

    fn refuse<T>(pointer: &str, kind: WireDefectKind) -> Result<T, WireDefect> {
        Err(WireDefect {
            pointer: pointer.to_owned(),
            kind,
        })
    }

    fn child(pointer: &str, name: impl std::fmt::Display) -> String {
        format!("{pointer}/{name}")
    }

    pub(super) mod source;

    /// The receiver remains a typed value even on certificate source arms.
    #[implements("FSpec-FR-418-AC-23")]
    pub(super) fn members(
        value: &Value,
        check_argument: fn(&Value, &str) -> Result<(), WireDefect>,
    ) -> Result<(), WireDefect> {
        if let Some(receiver) = value.get("receiver").filter(|receiver| !receiver.is_null()) {
            typed_value(receiver, "/receiver")?;
        }
        for (index, argument) in value
            .get("arguments")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .enumerate()
        {
            check_argument(argument, &child("/arguments", index))?;
        }
        Ok(())
    }

    #[implements("FR-941-AC-10")]
    fn object<'v>(
        value: &'v Value,
        pointer: &str,
        required: &[&str],
        optional: &[&str],
    ) -> Result<&'v Map<String, Value>, WireDefect> {
        let Some(map) = value.as_object() else {
            return refuse(pointer, WireDefectKind::WrongKind);
        };
        for name in map.keys() {
            if !required.contains(&name.as_str()) && !optional.contains(&name.as_str()) {
                return refuse(
                    &crate::shared_wire::join_pointer(&[pointer, "/"], Some(name)),
                    WireDefectKind::UnknownMember,
                );
            }
        }
        for name in required {
            if !map.contains_key(*name) {
                return refuse(&child(pointer, name), WireDefectKind::Missing);
            }
        }
        Ok(map)
    }

    fn member<'v>(map: &'v Map<String, Value>, name: &str) -> &'v Value {
        // Callers read only members `object` has proved present.
        map.get(name).unwrap_or(&Value::Null)
    }

    fn array<'v>(value: &'v Value, pointer: &str) -> Result<&'v [Value], WireDefect> {
        value.as_array().map(Vec::as_slice).ok_or(WireDefect {
            pointer: pointer.to_owned(),
            kind: WireDefectKind::WrongKind,
        })
    }

    fn text(value: &Value, pointer: &str) -> Result<String, WireDefect> {
        match value.as_str() {
            Some("") => refuse(pointer, WireDefectKind::Invalid),
            Some(text) => Ok(text.to_owned()),
            None => refuse(pointer, WireDefectKind::WrongKind),
        }
    }

    fn count(value: &Value, pointer: &str) -> Result<u64, WireDefect> {
        match value.as_u64() {
            Some(count) if count <= MAX_COUNT => Ok(count),
            Some(_) => refuse(pointer, WireDefectKind::Invalid),
            None => refuse(
                pointer,
                if value.is_number() {
                    WireDefectKind::Invalid
                } else {
                    WireDefectKind::WrongKind
                },
            ),
        }
    }

    /// The canonical integer spelling `value` holds: `0`, or an optional `-`
    /// and digits without a leading zero. The schema check reads the spelling
    /// only; it constructs no integer.
    fn integer<'v>(value: &'v Value, pointer: &str) -> Result<&'v str, WireDefect> {
        let Some(spelling) = value.as_str() else {
            return refuse(pointer, WireDefectKind::WrongKind);
        };
        let digits = spelling.strip_prefix('-').unwrap_or(spelling);
        let canonical = !digits.is_empty()
            && digits.bytes().all(|byte| byte.is_ascii_digit())
            && (digits == "0" || !digits.starts_with('0'))
            && spelling != "-0";
        if !canonical {
            return refuse(pointer, WireDefectKind::Invalid);
        }
        Ok(spelling)
    }

    fn positive_integer<'v>(value: &'v Value, pointer: &str) -> Result<&'v str, WireDefect> {
        let spelling = integer(value, pointer)?;
        if spelling == "0" || spelling.starts_with('-') {
            return refuse(pointer, WireDefectKind::Invalid);
        }
        Ok(spelling)
    }

    /// Checks `value` against the schema's `TypedValue` definition (FSpec
    /// FR-181): a closed object per `type`.
    #[ix_trace_rs::string_edge]
    #[implements("FR-356-AC-5")]
    pub(crate) fn typed_value(value: &Value, pointer: &str) -> Result<(), WireDefect> {
        walk(value, pointer, Domain::Model)
    }

    /// Model trace arguments have a smaller schema than the payloads that
    /// a protocol record can carry.
    #[derive(Clone, Copy, PartialEq, Eq)]
    pub(super) enum Domain {
        Model,
        Protocol,
    }

    #[implements("FR-941-AC-10")]
    pub(super) fn walk(value: &Value, pointer: &str, domain: Domain) -> Result<(), WireDefect> {
        let mut stack: Vec<Pending<'_>> = Vec::new();
        stack.extend(typed_shallow(value, pointer, domain)?);
        while let Some(top) = stack.last_mut() {
            match top.next_child()? {
                Some((inner, at)) => stack.extend(typed_shallow(inner, &at, domain)?),
                None => {
                    stack.pop();
                }
            }
        }
        Ok(())
    }

    /// The nested `TypedValue`s of a value, still to check in order.
    enum Pending<'v> {
        One(Option<(&'v Value, String)>),
        Elements {
            items: std::iter::Enumerate<std::slice::Iter<'v, Value>>,
            base: String,
            nullable: bool,
        },
        Map {
            items: std::iter::Enumerate<std::slice::Iter<'v, Value>>,
            base: String,
            pending: Option<(&'v Value, String)>,
        },
        Fields {
            items: std::iter::Enumerate<std::slice::Iter<'v, Value>>,
            base: String,
        },
    }

    impl<'v> Pending<'v> {
        /// The next nested value and its pointer, after the checks its row needs.
        #[implements("FR-941-AC-10")]
        fn next_child(&mut self) -> Result<Option<(&'v Value, String)>, WireDefect> {
            match self {
                Self::One(inner) => Ok(inner.take()),
                Self::Elements {
                    items,
                    base,
                    nullable,
                } => Ok(items
                    .find(|(_, item)| !*nullable || !item.is_null())
                    .map(|(index, element)| (element, child(base, index)))),
                Self::Map {
                    items,
                    base,
                    pending,
                } => {
                    if let Some(value) = pending.take() {
                        return Ok(Some(value));
                    }
                    let Some((index, entry)) = items.next() else {
                        return Ok(None);
                    };
                    let at = child(base, index);
                    let row = object(entry, &at, &["key", "value"], &[])?;
                    *pending = Some((member(row, "value"), child(&at, "value")));
                    Ok(Some((member(row, "key"), child(&at, "key"))))
                }
                Self::Fields { items, base } => {
                    for (index, field) in items.by_ref() {
                        let at = child(base, index);
                        let row = object(field, &at, &["name", "value"], &[])?;
                        text(member(row, "name"), &child(&at, "name"))?;
                        match member(row, "value") {
                            Value::Null => {}
                            inner => return Ok(Some((inner, child(&at, "value")))),
                        }
                    }
                    Ok(None)
                }
            }
        }
    }

    /// Checks `value` itself against the schema's `TypedValue` definition (FSpec
    /// FR-181), and returns the nested values it holds, to check in order.
    #[implements("FR-941-AC-10")]
    fn typed_shallow<'v>(
        value: &'v Value,
        pointer: &str,
        domain: Domain,
    ) -> Result<Option<Pending<'v>>, WireDefect> {
        let at = |name: &str| child(pointer, name);
        let kind = match value.get("type") {
            Some(Value::String(kind)) => kind.as_str(),
            None if value.is_object() => return refuse(&at("type"), WireDefectKind::Missing),
            Some(_) => return refuse(&at("type"), WireDefectKind::WrongKind),
            None => return refuse(pointer, WireDefectKind::WrongKind),
        };
        let hex = |name: &str, width: usize, even: bool| -> Result<(), WireDefect> {
            let spelling = member_str(value, name).unwrap_or("");
            let digits = spelling
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte));
            let sized = if even {
                spelling.len().is_multiple_of(2)
            } else {
                spelling.len() == width
            };
            if digits && sized {
                Ok(())
            } else {
                refuse(&at(name), WireDefectKind::Invalid)
            }
        };
        let list =
            |map: &'v Map<String, Value>, name: &str| -> Result<Option<Pending<'v>>, WireDefect> {
                let base = at(name);
                let items = array(member(map, name), &base)?;
                Ok(Some(Pending::Elements {
                    items: items.iter().enumerate(),
                    base,
                    nullable: domain == Domain::Protocol && kind == "tuple",
                }))
            };
        let checked: Result<(), WireDefect> = match kind {
            "null" => object(value, pointer, &["type"], &[]).map(drop),
            "integer" => {
                let map = object(value, pointer, &["type", "value"], &[])?;
                integer(member(map, "value"), &at("value")).map(drop)
            }
            "boolean" => {
                let map = object(value, pointer, &["type", "value"], &[])?;
                match member(map, "value") {
                    Value::Bool(_) => Ok(()),
                    _ => refuse(&at("value"), WireDefectKind::WrongKind),
                }
            }
            "float32" => {
                object(value, pointer, &["type", "bits"], &[])?;
                match member_str(value, "bits") {
                    Some(_) => hex("bits", 8, false),
                    None => refuse(&at("bits"), WireDefectKind::WrongKind),
                }
            }
            "float64" => {
                object(value, pointer, &["type", "bits"], &[])?;
                match member_str(value, "bits") {
                    Some(_) => hex("bits", 16, false),
                    None => refuse(&at("bits"), WireDefectKind::WrongKind),
                }
            }
            "rational" => {
                let map = object(
                    value,
                    pointer,
                    &["type", "numerator", "denominator"],
                    &["unit"],
                )?;
                integer(member(map, "numerator"), &at("numerator"))?;
                positive_integer(member(map, "denominator"), &at("denominator"))?;
                map.get("unit")
                    .map_or(Ok(()), |unit| text(unit, &at("unit")).map(drop))
            }
            "decimal" => {
                let map = object(value, pointer, &["type", "coefficient", "scale"], &["unit"])?;
                integer(member(map, "coefficient"), &at("coefficient"))?;
                integer(member(map, "scale"), &at("scale"))?;
                map.get("unit")
                    .map_or(Ok(()), |unit| text(unit, &at("unit")).map(drop))
            }
            "text" => {
                let map = object(value, pointer, &["type", "value"], &[])?;
                match member(map, "value") {
                    Value::String(_) => Ok(()),
                    _ => refuse(&at("value"), WireDefectKind::WrongKind),
                }
            }
            "bytes" | "string" | "json_object" | "uuid" | "timestamp" | "clock_reference"
                if domain == Domain::Protocol =>
            {
                let field = match kind {
                    "timestamp" => "nanoseconds",
                    "clock_reference" => "place_id",
                    _ => "value",
                };
                let map = object(value, pointer, &["type", field], &[])?;
                if member(map, field).is_string() {
                    Ok(())
                } else {
                    refuse(&at(field), WireDefectKind::WrongKind)
                }
            }
            "map" if domain == Domain::Protocol => {
                let map = object(value, pointer, &["type", "entries"], &[])?;
                let base = at("entries");
                let items = array(member(map, "entries"), &base)?;
                return Ok(Some(Pending::Map {
                    items: items.iter().enumerate(),
                    base,
                    pending: None,
                }));
            }
            "option" => {
                let map = object(value, pointer, &["type", "value"], &[])?;
                match member(map, "value") {
                    Value::Null => Ok(()),
                    inner => return Ok(Some(Pending::One(Some((inner, at("value")))))),
                }
            }
            "set" | "bag" | "sequence" | "ordered-set" => {
                let map = object(value, pointer, &["type", "elements"], &[])?;
                return list(map, "elements");
            }
            "record" => {
                let map = object(value, pointer, &["type", "name", "fields"], &[])?;
                text(member(map, "name"), &at("name"))?;
                let base = at("fields");
                let items = array(member(map, "fields"), &base)?;
                return Ok(Some(Pending::Fields {
                    items: items.iter().enumerate(),
                    base,
                }));
            }
            "tuple" => {
                let map = object(value, pointer, &["type", "name", "components"], &[])?;
                text(member(map, "name"), &at("name"))?;
                return list(map, "components");
            }
            "enum" => {
                let map = object(value, pointer, &["type", "name", "member"], &[])?;
                text(member(map, "name"), &at("name"))?;
                text(member(map, "member"), &at("member")).map(drop)
            }
            "union" => {
                let map = object(
                    value,
                    pointer,
                    &["type", "name", "member", "components"],
                    &[],
                )?;
                text(member(map, "name"), &at("name"))?;
                text(member(map, "member"), &at("member"))?;
                return list(map, "components");
            }
            "reference" => {
                let map = object(
                    value,
                    pointer,
                    &["type", "universe", "object_type", "identity"],
                    &[],
                )?;
                node_id(member(map, "universe"), &at("universe"), domain)?;
                let object_type = member(map, "object_type");
                if domain == Domain::Protocol {
                    protocol_effective_id(object_type, &at("object_type"))?;
                } else {
                    effective_id(object_type, &at("object_type"))?;
                }
                text(member(map, "identity"), &at("identity")).map(drop)
            }
            _ => refuse(&at("type"), WireDefectKind::UnknownVariant),
        };
        checked.map(|()| None)
    }

    fn member_str<'v>(value: &'v Value, name: &str) -> Option<&'v str> {
        value.get(name).and_then(Value::as_str)
    }

    // The shared identity reader records the enclosing maps and the failed
    // rule. Complete the supplied-trace pointer down to its offending leaf.
    #[implements("FR-941-AC-10")]
    fn protocol_effective_id(value: &Value, pointer: &str) -> Result<(), WireDefect> {
        use crate::identity::FormDefectKind;
        let Err(defect) = crate::identity::check_effective_chain(value) else {
            return Ok(());
        };
        let original = defect.at.last() == Some(&"original");
        let mut at = pointer.to_owned();
        let mut current = value;
        for name in defect.at {
            at = child(&at, name);
            current = &current[name];
        }
        match defect.kind {
            FormDefectKind::UnknownMember(name) => refuse(
                &crate::shared_wire::join_pointer(&[&at, "/"], Some(name)),
                WireDefectKind::UnknownMember,
            ),
            FormDefectKind::MissingMember => {
                let names = if original {
                    ["package", "node"]
                } else {
                    ["owner_effective_type", "original"]
                };
                let missing = if current.get(names[0]).is_none() {
                    names[0]
                } else {
                    names[1]
                };
                refuse(&child(&at, missing), WireDefectKind::Missing)
            }
            FormDefectKind::WrongKind | FormDefectKind::NoOriginal => {
                if current.is_object() && original {
                    let member = if current["package"].is_string() {
                        "node"
                    } else {
                        "package"
                    };
                    return refuse(&child(&at, member), WireDefectKind::WrongKind);
                }
                refuse(&at, WireDefectKind::WrongKind)
            }
        }
    }

    fn effective_id(value: &Value, pointer: &str) -> Result<(), WireDefect> {
        if crate::identity::is_effective_form(value) {
            Ok(())
        } else {
            refuse(pointer, WireDefectKind::WrongKind)
        }
    }

    #[implements("FR-941-AC-10")]
    fn node_path<'a>(value: &'a Value, pointer: &str) -> Result<&'a [Value], WireDefect> {
        let map = object(value, pointer, &["ordinal", "package", "path"], &[])?;
        count(member(map, "ordinal"), &child(pointer, "ordinal"))?;
        text(member(map, "package"), &child(pointer, "package"))?;
        array(member(map, "path"), &child(pointer, "path"))
    }

    #[implements("FR-941-AC-10")]
    fn node_id(value: &Value, pointer: &str, domain: Domain) -> Result<(), WireDefect> {
        let path = node_path(value, pointer)?;
        if domain == Domain::Protocol {
            // A NodeId path segment is text or another complete NodeId.
            let mut stack = vec![(path.iter().enumerate(), child(pointer, "path"))];
            while let Some((items, base)) = stack.last_mut() {
                match items.next() {
                    Some((_, Value::String(_))) => {}
                    Some((index, node)) => {
                        let at = child(base, index);
                        let nested = node_path(node, &at)?;
                        stack.push((nested.iter().enumerate(), child(&at, "path")));
                    }
                    None => {
                        stack.pop();
                    }
                }
            }
        }
        Ok(())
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
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical identity")
    }

    fn written(operation: Value) -> Value {
        json!({"type": "transition", "operation": operation, "receiver": null, "arguments": []})
    }

    // The identity text and the written `operation`, by hand from FR-120. A
    // name that begins `ix://` is a name like any other, and a declaration
    // identity is written as its `node` URI, which a context-free reader reads
    // as that name.
    #[trace("TC-471", "FR-120-AC-39", "FR-120-AC-40")]
    #[test]
    fn a_transition_identity_reads_back_as_it_was_written() {
        for (identity, operation, read_back) in [
            (
                r#"{"node":"ix://a/b/C/d","package":"a/b"}"#,
                "ix://a/b/C/d",
                r#""ix://a/b/C/d""#,
            ),
            (r#""tick""#, "tick", r#""tick""#),
            (r#""ix://a/b/C/d""#, "ix://a/b/C/d", r#""ix://a/b/C/d""#),
        ] {
            let transition = model(identity);
            let wire =
                serde_json::to_value(TransitionIdentity::borrowed(&transition)).expect("writes");
            assert_eq!(wire, written(json!(operation)));
            let read = TransitionIdentity::read(&wire).expect("reads").into_model();
            assert_eq!(read.operation(), read_back);
            assert_eq!(read, model(read_back));
        }
    }

    /// A reference whose `identity` is `identity`.
    fn reference(identity: &str) -> Value {
        json!({"type": "reference", "identity": identity,
            "universe": {"package": "a/b", "path": ["C"], "ordinal": 0},
            "object_type": {"owner_effective_type": null,
                "original": {"package": "a/b", "node": "ix://a/b/C"}}})
    }

    #[trace("FSpec-FR-418-AC-23")]
    #[test]
    fn source_clock_arguments_are_closed_and_only_direct() {
        let limits = filament_canonical::Limits::new(1 << 20);
        let read = |value: &Value| TransitionIdentity::read_source_within(value, limits);
        let place = json!({
            "type":"clock_place","object":reference("c3a9"),
            "field":{"package":"a/b","node":"ix://a/b/C/age"},
            "path":[{"type":"field","name":"age"},{"type":"union","case":"Active"},
                {"type":"slot","index":"0"},{"type":"slot","index":"12"}]
        });
        let mut wire = written(json!("tick"));
        wire["arguments"] = json!([place]);
        assert!(TransitionIdentity::read_within(&wire, limits, true).is_err());
        let read_back = read(&wire).expect("direct source place");
        assert_eq!(serde_json::to_value(&read_back).unwrap(), wire);
        for (pointer, invalid) in [
            ("/object/identity", json!("")),
            ("/object/identity", json!("C3A9")),
            ("/object/universe/path", json!([{"node":0, "operand":1}])),
            ("/object/object_type/original/node", json!("")),
            ("/field/node", json!("")),
            ("/path", json!([])),
            ("/path/0", json!({"type":"slot","index":"0"})),
            ("/path/1/case", json!("")),
            ("/path/2/index", json!(0)),
            ("/path/2/index", json!("00")),
            ("/path/2/index", json!("-1")),
        ] {
            let mut malformed = wire.clone();
            *malformed["arguments"][0].pointer_mut(pointer).unwrap() = invalid;
            assert!(read(&malformed).is_err(), "accepted {malformed}");
        }
        let mut extra = wire.clone();
        extra["arguments"][0]["path"][0]["extra"] = Value::Null;
        assert!(read(&extra).is_err());
        wire["arguments"] = json!([{"type":"option","value":place}]);
        assert!(read(&wire).is_err());
        wire["arguments"] = json!([]);
        wire["receiver"] = place;
        assert!(read(&wire).is_err());
    }

    fn with_references(receiver: &str, nested: &str) -> Value {
        json!({"type": "transition", "operation": "tick", "receiver": reference(receiver),
            "arguments": [{"type": "sequence", "elements": [reference(nested)]}]})
    }

    // FSpec FR-181's `identity` is lowercase hexadecimal UTF-8: `c` is 63 and
    // U+00E9 is c3a9.
    #[trace("TC-1160", "FR-267-AC-32")]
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

    /// A canonical held transition whose one argument is `argument`.
    fn holding(argument: &Value) -> ModelTransition {
        let text = filament_canonical::to_vec(argument, filament_canonical::Limits::new(u64::MAX))
            .expect("canonical bytes");
        ModelTransition::new(
            r#""tick""#.to_owned(),
            None,
            vec![String::from_utf8(text).expect("UTF-8")],
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical identity")
    }

    // `a` is 61 and `a b` is 612062. As text, `a b` sorts before `a` (space
    // 0x20 before the quote 0x22); in hex, 61 sorts before 612062 (the quote
    // before the digit 2).
    #[trace("TC-1160", "FR-267-AC-32")]
    #[test]
    fn sets_bags_and_maps_of_references_are_ordered_by_the_bytes_they_are_written_as() {
        let entry = |identity: &str| {
            json!({"key": reference(identity),
                "value": {"type": "set", "elements": [reference(identity)]}})
        };
        let value = |first: &str, second: &str| {
            json!({"type": "sequence", "elements": [
                {"type": "set", "elements": [reference(first), reference(second)]},
                {"type": "bag", "elements": [reference(first), reference(second)]},
                {"type": "map", "entries": [entry(first), entry(second)]},
                {"type": "ordered-set", "elements": [reference(first), reference(second)]},
            ]})
        };
        let mut held = value("a b", "a");
        // An ordered set keeps its order in both spellings.
        held["elements"][3] = json!({"type": "ordered-set",
            "elements": [reference("a b"), reference("a")]});
        let mut wire = value("61", "612062");
        wire["elements"][3] = json!({"type": "ordered-set",
            "elements": [reference("612062"), reference("61")]});

        let transition = holding(&held);
        let written =
            serde_json::to_value(TransitionIdentity::borrowed(&transition)).expect("writes");
        assert_eq!(written["arguments"], json!([wire]));
        let read = TransitionIdentity::read(&written)
            .expect("reads")
            .into_model();
        assert_eq!(read, transition);
    }

    #[trace("TC-1160", "FR-267-AC-32")]
    #[test]
    fn an_empty_object_identity_is_not_written() {
        let transition = holding(&reference(""));
        assert!(serde_json::to_value(TransitionIdentity::borrowed(&transition)).is_err());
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

#[cfg(test)]
mod deep_tests {
    use super::{respell_references, RespellRefusal};
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    /// FR-356-AC-5: a reference 100,000 levels deep is respelled on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-5")]
    #[test]
    fn respell_references_walks_a_deep_value_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut value = json!({"type": "reference", "identity": "abc"});
                for _ in 0..100_000 {
                    value = Value::Array(vec![value]);
                }
                let spell = |identity: &str| Some(identity.to_uppercase());
                let limits = filament_canonical::Limits::new(1 << 20);
                let respelled = respell_references(&mut value, "", &spell, limits)
                    .expect("the deep value respells");
                assert!(respelled);
                fsl_foundation::node_wire::discard_node_json(value);
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
    }

    /// A `TypedValue` nested 100,000 deep checks on a 512 KiB stack, where it
    /// once met a depth cap, and a defect at the bottom is still refused.
    #[trace("FR-356-AC-5", "TC-902")]
    #[test]
    fn a_deeply_nested_typed_value_checks_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                for (leaf, accepted) in [
                    (json!({"type": "integer", "value": "1"}), true),
                    (json!({"type": "integer", "value": "01"}), false),
                ] {
                    let mut value = leaf;
                    for _ in 0..100_000 {
                        let mut wrapper = serde_json::Map::new();
                        wrapper.insert("type".to_owned(), json!("option"));
                        wrapper.insert("value".to_owned(), value);
                        value = Value::Object(wrapper);
                    }
                    assert_eq!(super::typed::typed_value(&value, "/v").is_ok(), accepted);
                    // serde_json drops recursively; discard it from a heap stack.
                    fsl_foundation::node_wire::discard_node_json(value);
                }
            })
            .expect("the thread starts")
            .join()
            .expect("the check does not overflow the stack");
    }

    /// FR-267-AC-32: an identity with no spelling is refused at its pointer.
    #[trace("FR-267-AC-32")]
    #[test]
    fn an_unspelled_identity_is_the_typed_refusal_at_its_pointer() {
        let mut value = json!({"type": "reference", "identity": "abc"});
        let spell = |_: &str| None;
        let limits = filament_canonical::Limits::new(1 << 20);
        assert_eq!(
            respell_references(&mut value, "", &spell, limits),
            Err(RespellRefusal::Identity {
                pointer: "/identity".to_owned()
            })
        );
    }
}

// The legacy mutating renderer and strict borrowed writer use these same
// reference and collection rules. They define no protocol field schema.
fn reference_kind(kind: Option<&str>) -> bool {
    kind == Some("reference")
}

fn respelled_collection(kind: Option<&str>) -> Option<(&'static str, Option<&'static str>)> {
    match kind {
        Some("set" | "bag") => Some(("elements", None)),
        Some("map") => Some(("entries", Some("key"))),
        _ => None,
    }
}

/// Fund the original native transition projection and its existing wire spelling.
#[implements("FR-286-AC-41")]
pub fn protocol_transition_wire_with_budget(
    transition: &fsl_eval::simulation::protocol::ProtocolTransition,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<Vec<u8>, fsl_eval::simulation::model::ModelKeyError> {
    let native = fsl_eval::simulation::protocol::transition_bytes_with_budget(
        transition, identity, ctx,
    )?;
    protocol_wire_from_native(&native, identity, ctx)
}

/// Fund the original native send projection and its existing wire spelling.
#[implements("FR-286-AC-41")]
pub fn protocol_send_record_wire_with_budget(
    record: &fsl_eval::simulation::protocol::SendRecord,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<Vec<u8>, fsl_eval::simulation::model::ModelKeyError> {
    let native = fsl_eval::simulation::protocol::send_record_bytes_with_budget(
        record, identity, ctx,
    )?;
    protocol_wire_from_native(&native, identity, ctx)
}

/// Re-encode native protocol bytes through the shared canonical protocol wire.
///
/// # Errors
/// Returns the original admission, cancellation or protocol wire encoding error.
#[implements("FR-286-AC-41")]
pub fn protocol_wire_from_native(
    native: &[u8],
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<Vec<u8>, fsl_eval::simulation::model::ModelKeyError> {
    let scope = ProtocolWireScope {
        bounds: ctx.bounds(),
        storage: ctx.builder(),
        held: std::cell::RefCell::new(None),
        identity,
        refused: std::cell::RefCell::new(None),
    };
    // This is the shared canonical reader of the actual native writer's
    // bytes, not another protocol decoder or a supplied-state parser.
    let result = filament_canonical::read_with_reservation(
        native,
        identity.input_bytes,
        &mut ProtocolWireReservation(&scope),
    );
    let document = scope.finish_read(result)?;
    let ceiling = written_ceiling(native.len())
        .ok_or(fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?;
    let (arena, root) = ProtocolWireArena::project(document.root(), &scope, ceiling)?;
    scope.canonical(ceiling, |writer| arena.write(root, writer))
}

struct ProtocolWireScope<'a> {
    bounds: &'a filament_exact::Bounds,
    storage: &'a filament_exact::StorageBudget,
    held: std::cell::RefCell<Option<filament_exact::StorageLease>>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    refused: std::cell::RefCell<Option<fsl_eval::simulation::model::ModelKeyError>>,
}

impl ProtocolWireScope<'_> {
    fn poll(&self) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        if let Some(error) = self.refused.borrow().as_ref() {
            return Err(error.clone());
        }
        self.bounds
            .poll()
            .map_err(fsl_eval::simulation::model::ModelKeyError::Stopped)
    }
    fn work(&self, units: usize) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        self.poll()?;
        u64::try_from(units)
            .map_err(|_| fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?;
        self.poll()
    }
    fn admit(&self, bytes: usize) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        self.poll()?;
        let bytes = u64::try_from(bytes)
            .map_err(|_| fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?;
        let mut held = self.held.borrow_mut();
        match held.as_mut() {
            Some(lease) => {
                let total = lease
                    .bytes()
                    .checked_add(bytes)
                    .ok_or(fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?;
                lease.resize(total)?;
            }
            None => *held = Some(self.storage.reserve(bytes)?),
        }
        drop(held);
        self.poll()
    }
    fn reserve<T>(
        &self,
        list: &mut Vec<T>,
        extra: usize,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        let needed = list
            .len()
            .checked_add(extra)
            .ok_or(fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?;
        if needed > list.capacity() {
            let target = list
                .capacity()
                .checked_mul(2)
                .ok_or(fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?
                .max(needed);
            let bytes = target
                .checked_mul(size_of::<T>())
                .ok_or(fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?;
            self.admit(bytes)?;
            list.try_reserve_exact(target - list.len()).map_err(|_| {
                fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: bytes },
                )
            })?;
        }
        Ok(())
    }
    fn push<T>(
        &self,
        list: &mut Vec<T>,
        value: T,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        self.work(1)?;
        self.reserve(list, 1)?;
        list.push(value);
        Ok(())
    }
    fn fail(&self, error: fsl_eval::simulation::model::ModelKeyError) -> filament_canonical::Error {
        let mut first = self.refused.borrow_mut();
        if first.is_none() {
            *first = Some(error);
        }
        filament_canonical::Error::ReservationDenied { requested: 0 }
    }
    fn finish<T>(
        &self,
        result: Result<T, filament_canonical::Error>,
    ) -> Result<T, fsl_eval::simulation::model::ModelKeyError> {
        let physical = self.refused.borrow().is_none()
            && matches!(result, Err(filament_canonical::Error::Allocation { .. }));
        if self.refused.borrow().is_none() && !physical {
            self.poll()?;
        }
        if let Some(error) = self.refused.borrow_mut().take() {
            return Err(error);
        }
        result.map_err(|error| match error {
            filament_canonical::Error::Limit(_) | filament_canonical::Error::Allocation { .. } => {
                fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::of(&error, self.identity),
                )
            }
            filament_canonical::Error::ReservationDenied { .. } => {
                fsl_eval::simulation::model::ModelKeyError::Unsupported("protocol wire reservation")
            }
            _ => {
                fsl_eval::simulation::model::ModelKeyError::Unsupported("protocol wire projection")
            }
        })
    }
    fn finish_read(
        &self,
        result: Result<filament_canonical::Document, filament_canonical::ReadError>,
    ) -> Result<filament_canonical::Document, fsl_eval::simulation::model::ModelKeyError> {
        let physical = self.refused.borrow().is_none()
            && matches!(
                result,
                Err(filament_canonical::ReadError::Allocation { .. })
            );
        if self.refused.borrow().is_none() && !physical {
            self.poll()?;
        }
        if let Some(error) = self.refused.borrow_mut().take() {
            return Err(error);
        }
        result.map_err(|error| match error {
            filament_canonical::ReadError::Allocation { requested } => {
                fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                )
            }
            filament_canonical::ReadError::Limit(limit) => {
                fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::of(
                        &filament_canonical::Error::Limit(limit),
                        self.identity,
                    ),
                )
            }
            filament_canonical::ReadError::ReservationDenied { .. }
            | filament_canonical::ReadError::AdmissionDenied { .. } => {
                fsl_eval::simulation::model::ModelKeyError::Unsupported("protocol wire reservation")
            }
            _ => fsl_eval::simulation::model::ModelKeyError::Unsupported(
                "native canonical protocol document",
            ),
        })
    }
    fn canonical(
        &self,
        limits: filament_canonical::Limits,
        write: impl FnOnce(
            &mut filament_canonical::Writer<'_, ProtocolWireOutput<'_, '_>>,
        ) -> Result<(), filament_canonical::Error>,
    ) -> Result<Vec<u8>, fsl_eval::simulation::model::ModelKeyError> {
        self.poll()?;
        let mut output = ProtocolWireOutput {
            scope: self,
            bytes: Vec::new(),
        };
        let mut admission = ProtocolWireReservation(self);
        let mut writer =
            filament_canonical::Writer::with_reservation(&mut output, limits, &mut admission);
        let result = write(&mut writer).and_then(|()| writer.finish().map(|_| ()));
        self.finish(result)?;
        Ok(output.bytes)
    }
    fn lookup<'d>(
        &self,
        node: filament_canonical::NodeRef<'d>,
        name: &str,
    ) -> Result<Option<filament_canonical::NodeRef<'d>>, fsl_eval::simulation::model::ModelKeyError>
    {
        self.work(1)?;
        if let filament_canonical::Node::Object(members) = node.node() {
            let mut members = members.into_iter();
            loop {
                self.work(1)?;
                let Some((field, value)) = members.next() else {
                    break;
                };
                self.work(field.len().min(name.len()).saturating_add(1))?;
                if field == name {
                    return Ok(Some(value));
                }
            }
        }
        Ok(None)
    }
    fn kind<'d>(
        &self,
        node: filament_canonical::NodeRef<'d>,
    ) -> Result<Option<&'d str>, fsl_eval::simulation::model::ModelKeyError> {
        Ok(match self.lookup(node, "type")?.map(|node| node.node()) {
            Some(filament_canonical::Node::String(text)) => Some(text),
            _ => None,
        })
    }
    fn hex(&self, text: &str) -> Result<String, fsl_eval::simulation::model::ModelKeyError> {
        let Some(digits) = identity_digits(text) else {
            return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                "native reference wire identity",
            ));
        };
        let count = text
            .len()
            .checked_mul(2)
            .ok_or(fsl_eval::simulation::model::ModelKeyError::SizeOverflow)?;
        self.work(count)?;
        self.admit(count)?;
        let mut written = String::new();
        written.try_reserve_exact(count).map_err(|_| {
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: count },
            )
        })?;
        written.extend(digits);
        Ok(written)
    }
}
struct ProtocolWireReservation<'s, 'a>(&'s ProtocolWireScope<'a>);
impl filament_canonical::Reservation for ProtocolWireReservation<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.0.admit(bytes).map_err(|error| {
            self.0.fail(error);
            filament_canonical::ReservationDenied
        })
    }
    fn request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        let result = match request {
            filament_canonical::ReservationRequest::Work { units, .. } => self.0.work(units),
            filament_canonical::ReservationRequest::Capacity { bytes }
            | filament_canonical::ReservationRequest::Initialized { bytes, .. } => {
                self.0.admit(bytes)
            }
            _ => Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                "canonical admission request",
            )),
        };
        result.map_err(|error| {
            self.0.fail(error);
            filament_canonical::ReservationDenied
        })
    }
}
struct ProtocolWireOutput<'s, 'a> {
    scope: &'s ProtocolWireScope<'a>,
    bytes: Vec<u8>,
}
impl filament_canonical::Sink for ProtocolWireOutput<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        self.scope
            .work(bytes.len())
            .and_then(|()| self.scope.reserve(&mut self.bytes, bytes.len()))
            .map_err(|error| self.scope.fail(error))?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

// Flat codec arena: references borrow the one canonical reader; transformed
// names are the original names, and only hexadecimal identity text is owned.
// Neither construction nor drop recurses through the document.
enum ProtocolWireNode<'d> {
    Native(filament_canonical::NodeRef<'d>),
    Hex(String),
    Array(Vec<usize>),
    Object(Vec<(&'d str, usize)>),
}
struct ProtocolWireArena<'d> {
    nodes: Vec<ProtocolWireNode<'d>>,
}
impl<'d> ProtocolWireArena<'d> {
    fn store(
        &mut self,
        node: ProtocolWireNode<'d>,
        scope: &ProtocolWireScope<'_>,
    ) -> Result<usize, fsl_eval::simulation::model::ModelKeyError> {
        let index = self.nodes.len();
        scope.push(&mut self.nodes, node)?;
        Ok(index)
    }
    fn project(
        root: filament_canonical::NodeRef<'d>,
        scope: &ProtocolWireScope<'_>,
        ceiling: filament_canonical::Limits,
    ) -> Result<(Self, usize), fsl_eval::simulation::model::ModelKeyError> {
        enum Task<'d> {
            Enter(filament_canonical::NodeRef<'d>, bool),
            Array(
                filament_canonical::NodeRef<'d>,
                filament_canonical::Items<'d>,
                usize,
            ),
            Object(
                filament_canonical::NodeRef<'d>,
                filament_canonical::Members<'d>,
                usize,
                bool,
            ),
        }
        let mut arena = Self { nodes: Vec::new() };
        let mut tasks = Vec::new();
        let mut results: Vec<(usize, bool)> = Vec::new();
        scope.push(&mut tasks, Task::Enter(root, false))?;
        loop {
            scope.work(1)?;
            let Some(task) = tasks.pop() else { break };
            match task {
                Task::Enter(node, hex) => match node.node() {
                    filament_canonical::Node::String(text) if hex => {
                        let text = scope.hex(text)?;
                        let index = arena.store(ProtocolWireNode::Hex(text), scope)?;
                        scope.push(&mut results, (index, true))?;
                    }
                    filament_canonical::Node::Array(items) => {
                        scope.push(&mut tasks, Task::Array(node, items, results.len()))?
                    }
                    filament_canonical::Node::Object(members) => {
                        let kind = scope.kind(node)?;
                        scope.work(kind.map_or(1, |kind| kind.len().min("reference".len()) + 1))?;
                        scope.push(
                            &mut tasks,
                            Task::Object(node, members, results.len(), reference_kind(kind)),
                        )?;
                    }
                    _ => {
                        let index = arena.store(ProtocolWireNode::Native(node), scope)?;
                        scope.push(&mut results, (index, false))?;
                    }
                },
                Task::Array(node, mut items, start) => {
                    scope.work(1)?;
                    if let Some(child) = items.next() {
                        scope.push(&mut tasks, Task::Array(node, items, start))?;
                        scope.push(&mut tasks, Task::Enter(child, false))?;
                        continue;
                    }
                    let filament_canonical::Node::Array(original) = node.node() else {
                        return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                            "native array projection",
                        ));
                    };
                    if results.len().checked_sub(start) != Some(original.len()) {
                        return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                            "native array child count",
                        ));
                    }
                    let mut changed = false;
                    let mut children = Vec::new();
                    let mut drained = results.drain(start..);
                    loop {
                        scope.work(1)?;
                        let Some((index, different)) = drained.next() else {
                            break;
                        };
                        changed |= different;
                        scope.push(&mut children, index)?;
                    }
                    drop(drained);
                    let value = if changed {
                        ProtocolWireNode::Array(children)
                    } else {
                        ProtocolWireNode::Native(node)
                    };
                    let index = arena.store(value, scope)?;
                    scope.push(&mut results, (index, changed))?;
                }
                Task::Object(node, mut members, start, reference) => {
                    scope.work(1)?;
                    if let Some((name, child)) = members.next() {
                        scope.work(name.len().min("identity".len()) + 1)?;
                        let hex = reference && name == "identity";
                        scope.push(&mut tasks, Task::Object(node, members, start, reference))?;
                        scope.push(&mut tasks, Task::Enter(child, hex))?;
                        continue;
                    }
                    let filament_canonical::Node::Object(original) = node.node() else {
                        return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                            "native object projection",
                        ));
                    };
                    if results.len().checked_sub(start) != Some(original.len()) {
                        return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                            "native object child count",
                        ));
                    }
                    let mut changed = false;
                    let mut fields = Vec::new();
                    let mut drained = original.zip(results.drain(start..));
                    loop {
                        scope.work(1)?;
                        let Some(((name, _), (index, different))) = drained.next() else {
                            break;
                        };
                        changed |= different;
                        scope.push(&mut fields, (name, index))?;
                    }
                    drop(drained);
                    if changed {
                        let kind = scope.kind(node)?;
                        scope.work(10)?;
                        if let Some((member, key)) = respelled_collection(kind) {
                            let mut members = fields.iter();
                            loop {
                                scope.work(1)?;
                                let Some((name, index)) = members.next() else {
                                    break;
                                };
                                scope.work(name.len().min(member.len()) + 1)?;
                                if *name == member {
                                    arena.sort_array(*index, key, scope, ceiling)?;
                                    break;
                                }
                            }
                        }
                    }
                    let value = if changed {
                        ProtocolWireNode::Object(fields)
                    } else {
                        ProtocolWireNode::Native(node)
                    };
                    let index = arena.store(value, scope)?;
                    scope.push(&mut results, (index, changed))?;
                }
            }
        }
        match results.as_slice() {
            [(root, _)] => Ok((arena, *root)),
            _ => Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                "native wire projection root",
            )),
        }
    }

    fn lookup(
        &self,
        index: usize,
        name: &str,
        scope: &ProtocolWireScope<'_>,
    ) -> Result<Option<usize>, fsl_eval::simulation::model::ModelKeyError> {
        scope.work(1)?;
        match self.nodes.get(index) {
            Some(ProtocolWireNode::Object(fields)) => {
                let mut members = fields.iter();
                loop {
                    scope.work(1)?;
                    let Some((field, value)) = members.next() else {
                        break;
                    };
                    scope.work(field.len().min(name.len()) + 1)?;
                    if *field == name {
                        return Ok(Some(*value));
                    }
                }
                Ok(None)
            }
            _ => Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                "projected map entry",
            )),
        }
    }

    fn sort_array(
        &mut self,
        index: usize,
        key: Option<&str>,
        scope: &ProtocolWireScope<'_>,
        ceiling: filament_canonical::Limits,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        let native = match self.nodes.get(index) {
            Some(ProtocolWireNode::Native(node)) => Some(*node),
            Some(ProtocolWireNode::Array(_)) => None,
            _ => return Ok(()),
        };
        let mut children = if let Some(native) = native {
            let filament_canonical::Node::Array(items) = native.node() else {
                return Ok(());
            };
            let mut children = Vec::new();
            let mut items = items.into_iter();
            loop {
                scope.work(1)?;
                let Some(item) = items.next() else { break };
                let child = self.store(ProtocolWireNode::Native(item), scope)?;
                scope.push(&mut children, child)?;
            }
            children
        } else {
            let Some(ProtocolWireNode::Array(children)) = self.nodes.get_mut(index) else {
                return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                    "projected collection",
                ));
            };
            std::mem::take(children)
        };
        let mut keyed = Vec::new();
        let mut ordered = children.iter().copied().enumerate();
        loop {
            scope.work(1)?;
            let Some((ordinal, child)) = ordered.next() else {
                break;
            };
            let bytes = scope.canonical(ceiling, |writer| match key {
                None => self.write(child, writer),
                Some(key) => match self.nodes.get(child) {
                    Some(ProtocolWireNode::Native(node)) => {
                        let selected = scope
                            .lookup(*node, key)
                            .map_err(|error| scope.fail(error))?
                            .ok_or_else(|| {
                                scope.fail(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                                    "native map entry key",
                                ))
                            })?;
                        filament_canonical::Encode::encode_into(&selected, writer)
                    }
                    _ => {
                        let selected = self
                            .lookup(child, key, scope)
                            .map_err(|error| scope.fail(error))?
                            .ok_or_else(|| {
                                scope.fail(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                                    "projected map entry key",
                                ))
                            })?;
                        self.write(selected, writer)
                    }
                },
            })?;
            scope.push(&mut keyed, (bytes, ordinal, child))?;
        }
        sort_protocol_wire_keys(&mut keyed, scope)?;
        let mut ordered = children.iter_mut().zip(keyed);
        loop {
            scope.work(1)?;
            let Some((slot, (_, _, child))) = ordered.next() else {
                break;
            };
            *slot = child;
        }
        drop(ordered);
        self.nodes[index] = ProtocolWireNode::Array(children);
        Ok(())
    }

    fn write<S: filament_canonical::Sink + ?Sized>(
        &self,
        root: usize,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        enum Task<'a> {
            Node(usize),
            Name(&'a str),
            EndArray,
            EndObject,
        }
        let mut tasks = Vec::new();
        writer.reserve_list(&mut tasks, 1)?;
        writer.admit_initialized(
            filament_canonical::InitializedKind::EncodeTask,
            size_of::<Task<'_>>(),
        )?;
        tasks.push(Task::Node(root));
        loop {
            writer.admit_work(filament_canonical::WorkKind::DocumentVisit, 1)?;
            let Some(task) = tasks.pop() else { break };
            match task {
                Task::Name(name) => writer.name(name)?,
                Task::EndArray => writer.end_array()?,
                Task::EndObject => writer.end_object()?,
                Task::Node(index) => match self.nodes.get(index) {
                    Some(ProtocolWireNode::Native(node)) => {
                        filament_canonical::Encode::encode_into(node, writer)?
                    }
                    Some(ProtocolWireNode::Hex(text)) => writer.string(text)?,
                    Some(ProtocolWireNode::Array(children)) => {
                        writer.begin_array()?;
                        let count = children.len().checked_add(1).ok_or(
                            filament_canonical::Error::Allocation {
                                requested: usize::MAX,
                            },
                        )?;
                        writer.reserve_list(&mut tasks, count)?;
                        writer.admit_initialized(
                            filament_canonical::InitializedKind::EncodeTask,
                            count.checked_mul(size_of::<Task<'_>>()).ok_or(
                                filament_canonical::Error::Allocation {
                                    requested: usize::MAX,
                                },
                            )?,
                        )?;
                        tasks.push(Task::EndArray);
                        let mut children = children.iter().rev();
                        loop {
                            writer.admit_work(filament_canonical::WorkKind::DocumentVisit, 1)?;
                            let Some(index) = children.next() else { break };
                            tasks.push(Task::Node(*index));
                        }
                    }
                    Some(ProtocolWireNode::Object(fields)) => {
                        writer.begin_object()?;
                        let count = fields
                            .len()
                            .checked_mul(2)
                            .and_then(|count| count.checked_add(1))
                            .ok_or(filament_canonical::Error::Allocation {
                                requested: usize::MAX,
                            })?;
                        writer.reserve_list(&mut tasks, count)?;
                        writer.admit_initialized(
                            filament_canonical::InitializedKind::EncodeTask,
                            count.checked_mul(size_of::<Task<'_>>()).ok_or(
                                filament_canonical::Error::Allocation {
                                    requested: usize::MAX,
                                },
                            )?,
                        )?;
                        tasks.push(Task::EndObject);
                        let mut members = fields.iter().rev();
                        loop {
                            writer.admit_work(filament_canonical::WorkKind::DocumentVisit, 1)?;
                            let Some((name, index)) = members.next() else {
                                break;
                            };
                            tasks.push(Task::Node(*index));
                            tasks.push(Task::Name(name));
                        }
                    }
                    None => {
                        return Err(filament_canonical::Error::Serialize(
                            "native wire arena node".into(),
                        ));
                    }
                },
            }
        }
        Ok(())
    }
}

fn sort_protocol_wire_keys<T>(
    keyed: &mut [(Vec<u8>, usize, T)],
    scope: &ProtocolWireScope<'_>,
) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
    fn sift<T>(
        keyed: &mut [(Vec<u8>, usize, T)],
        mut root: usize,
        scope: &ProtocolWireScope<'_>,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        while root < keyed.len() / 2 {
            scope.work(1)?;
            let mut child = root * 2 + 1;
            if child + 1 < keyed.len() {
                scope.work(
                    keyed[child]
                        .0
                        .len()
                        .min(keyed[child + 1].0.len())
                        .saturating_add(2),
                )?;
                if (&keyed[child].0, keyed[child].1) < (&keyed[child + 1].0, keyed[child + 1].1) {
                    child += 1;
                }
            }
            scope.work(
                keyed[root]
                    .0
                    .len()
                    .min(keyed[child].0.len())
                    .saturating_add(2),
            )?;
            if (&keyed[root].0, keyed[root].1) >= (&keyed[child].0, keyed[child].1) {
                break;
            }
            scope.work(1)?;
            keyed.swap(root, child);
            root = child;
        }
        Ok(())
    }
    for root in (0..keyed.len() / 2).rev() {
        sift(keyed, root, scope)?;
    }
    for end in (1..keyed.len()).rev() {
        scope.work(1)?;
        keyed.swap(0, end);
        sift(&mut keyed[..end], 0, scope)?;
    }
    Ok(())
}
