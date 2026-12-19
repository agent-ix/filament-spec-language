// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-091 "Native scalar literals": the calls `UUID("...")`, `Timestamp(n)`,
//! `Text("...")`, `Bytes("...")` and `JsonObject("...")` check to their
//! typed literal values.
//!
//! These spellings are ordinary calls to S2; here the native literal
//! constructor of that name is one candidate beside the unit's declared
//! functions and tuples of the same name, and exactly one candidate is
//! required. The quoted `String` literal needs no resolution and is typed in
//! the typing loop.

use filament_checked::node::{CheckedLiteral, NodeKind};
use filament_exact::{
    admit_text, Integer, JsonObject, Outcome, TextPayload, Timestamp, Uuid, Value, ValueType,
};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};

use super::{mismatch, node, Typer};
use crate::check::refusal::{CheckCause, SemanticCheckRefusal};
use crate::check::source_facts::NodeDraft;
use crate::check::type_form::{IntegerOutsideI128, IntegerSite};
use fsl_forms::{ExprNode, ExprRef};
use ix_trace_rs::implements;

/// The native types that have a call-shaped literal.
#[derive(Clone, Copy)]
pub(super) enum NativeConstructor {
    /// `UUID("...")`.
    Uuid,
    /// `Timestamp(n)`.
    Timestamp,
    /// `Text("...")`.
    Text,
    /// `Bytes("hex...")`.
    Bytes,
    /// `JsonObject("...")`.
    JsonObject,
}

impl NativeConstructor {
    /// The constructor an unqualified call of `name` spells, if any.
    #[ix_trace_rs::string_edge]
    pub(super) fn named(name: &str) -> Option<Self> {
        match name {
            "UUID" => Some(Self::Uuid),
            "Timestamp" => Some(Self::Timestamp),
            "Text" => Some(Self::Text),
            "Bytes" => Some(Self::Bytes),
            "JsonObject" => Some(Self::JsonObject),
            _ => None,
        }
    }
}

impl Typer<'_> {
    /// The checked literal of the call `call` of the native constructor
    /// `constructor`, written `name(arguments)`.
    #[implements("FR-091-AC-56")]
    pub(super) fn native_literal(
        &self,
        constructor: NativeConstructor,
        name: &str,
        call: ExprRef<'_>,
        arguments: &[fsl_forms::ExprId],
        hint: Option<&ValueType>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        self.single_candidate(name, location)?;
        let [argument] = arguments else {
            return Err(mismatch(location));
        };
        let argument = call.at(*argument);
        let argument_location = location.child(0);
        match constructor {
            NativeConstructor::Uuid => {
                let ExprNode::String(literal) = argument.node() else {
                    return Err(mismatch(&argument_location));
                };
                let text = literal.text();
                let uuid = Uuid::from_canonical_text(text).map_err(|_| SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::MalformedUuidLiteral {
                        argument: text.to_owned(),
                    }),
                })?;
                Ok(node(
                    NodeKind::Literal(CheckedLiteral(Value::Uuid(uuid))),
                    ValueType::Uuid,
                    location,
                ))
            }
            NativeConstructor::Timestamp => {
                // `(magnitude, negated, where the magnitude literal sits)`.
                let (magnitude, negated, magnitude_location) = match argument.node() {
                    ExprNode::Integer(count) => (count, false, argument_location),
                    ExprNode::Negate(operand) => match argument.at(*operand).node() {
                        ExprNode::Integer(count) => (count, true, argument_location.child(0)),
                        _ => return Err(mismatch(&argument_location)),
                    },
                    _ => return Err(mismatch(&argument_location)),
                };
                // A count outside `i128` is refused as the positive literal
                // the argument writes, as FR-091's integer section states.
                if let Some(outside) = IntegerOutsideI128::of(IntegerSite::Literal, magnitude) {
                    return Err(SemanticCheckRefusal {
                        location: magnitude_location,
                        cause: Box::new(CheckCause::IntegerOutsideI128(outside)),
                    });
                }
                let count = if negated && *magnitude != Integer::from(0_i64) {
                    format!("-{magnitude}")
                } else {
                    magnitude.to_string()
                };
                let timestamp =
                    Timestamp::from_canonical_text(&count).map_err(|_| mismatch(location))?;
                Ok(node(
                    NodeKind::Literal(CheckedLiteral(Value::Timestamp(timestamp))),
                    ValueType::Timestamp,
                    location,
                ))
            }
            NativeConstructor::Text => {
                let Some(ValueType::Text(text_type)) = hint else {
                    return Err(mismatch(location));
                };
                let ExprNode::String(literal) = argument.node() else {
                    return Err(mismatch(&argument_location));
                };
                let text = literal.text();
                let profile = text_type.profile();
                let retained = profile
                    .normalization()
                    .map_or_else(|| text.to_owned(), |form| form.apply(text).collect());
                let retained_length = profile.length(&retained);
                if !(text_type.min()..=text_type.max()).contains(&retained_length) {
                    return Err(SemanticCheckRefusal {
                        location: location.clone(),
                        cause: Box::new(CheckCause::TextLiteralOutsideBounds {
                            argument: text.to_owned(),
                            min: text_type.min(),
                            max: text_type.max(),
                            profile,
                            retained_length,
                        }),
                    });
                }
                let text_type = *text_type;
                let payload = TextPayload::from_source_literal(text, literal.spelling());
                let text = match admit_text(
                    &payload,
                    &text_type,
                    self.exec.bounds(),
                    self.exec.storage().budget(),
                ) {
                    Outcome::Completed(text) => text,
                    Outcome::Stopped(stop) => {
                        return Err(crate::check::check::stop_refusal(location, stop))
                    }
                };
                Ok(node(
                    NodeKind::Literal(CheckedLiteral(Value::Text(text))),
                    ValueType::Text(text_type),
                    location,
                ))
            }
            NativeConstructor::Bytes => {
                let ExprNode::String(literal) = argument.node() else {
                    return Err(mismatch(&argument_location));
                };
                let text = literal.text();
                let malformed = || SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::MalformedBytesLiteral {
                        argument: text.to_owned(),
                    }),
                };
                if text.len() % 2 != 0 {
                    return Err(malformed());
                }
                let mut octets = Vec::with_capacity(text.len() / 2);
                for pair in text.as_bytes().as_chunks::<2>().0 {
                    let pair = std::str::from_utf8(pair).map_err(|_| malformed())?;
                    if !pair
                        .bytes()
                        .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
                    {
                        return Err(malformed());
                    }
                    let octet = u8::from_str_radix(pair, 16).map_err(|_| malformed())?;
                    octets.push(octet);
                }
                Ok(node(
                    NodeKind::Literal(CheckedLiteral(Value::Bytes(octets))),
                    ValueType::Bytes,
                    location,
                ))
            }
            NativeConstructor::JsonObject => {
                let ExprNode::String(literal) = argument.node() else {
                    return Err(mismatch(&argument_location));
                };
                let text = literal.text();
                let malformed = || SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::MalformedJsonObjectLiteral {
                        argument: text.to_owned(),
                    }),
                };
                let value = JsonObject::from_json_text(text).map_err(|_| malformed())?;
                if value.canonical_text() != text {
                    return Err(malformed());
                }
                Ok(node(
                    NodeKind::Literal(CheckedLiteral(Value::JsonObject(value))),
                    ValueType::JsonObject,
                    location,
                ))
            }
        }
    }

    /// Refuse `ambiguous_declaration`/`ambiguous-name` when the unit also
    /// declares a function or a type form named `name`: the native
    /// constructor is a second candidate with no span.
    pub(super) fn single_candidate(
        &self,
        name: &str,
        location: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        if let Some(index) = self.signatures().position(name) {
            return Err(SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::AmbiguousName {
                    name: name.to_owned(),
                    loci: vec![
                        location.clone(),
                        Location::root(Origin::Body {
                            function: name.to_owned(),
                            index,
                        }),
                    ],
                }),
            });
        }
        match self.type_named(name, location) {
            Err(refusal) if matches!(refusal.cause.as_ref(), CheckCause::AmbiguousName { .. }) => {
                Err(refusal)
            }
            _ => Ok(()),
        }
    }
}
