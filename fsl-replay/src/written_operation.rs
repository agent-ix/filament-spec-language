// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120's written `operation` of a transition: the one type every writer
//! and reader of that string uses, the one rule every writer spells it by and
//! the one rule it is read back by.

use std::collections::BTreeMap;

use filament_canonical::Limits;
use filament_semantic_value::model_transition::{InvalidModelTransition, ModelTransition};
use ix_trace_rs::implements;
use serde::Serialize;
use serde_json::Value;

/// The `operation` string of a written transition (FR-120).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(transparent)]
pub(crate) struct WrittenOperation(String);

impl WrittenOperation {
    /// The `operation` a writer writes for the identity text `text`. A text
    /// that is no JSON value is no name, and is written as itself.
    pub(crate) fn of(text: &str) -> Self {
        match serde_json::from_str::<Value>(text) {
            Ok(operation) => Self(Self::spelling(&operation, text).to_owned()),
            Err(_) => Self(text.to_owned()),
        }
    }

    /// FR-120's one writer rule, over the identity text `text` and its parsed
    /// value `operation`: a declaration identity text is written as its
    /// `node` URI (FSpec FR-181's qualified name), a name identity (a JSON
    /// string whose content is a name) as that name, and every other identity
    /// as `text` itself. No case copies.
    #[implements("FR-120-AC-40")]
    pub(crate) fn spelling<'a>(operation: &'a Value, text: &'a str) -> &'a str {
        if let Some(node) = Self::declaration_node(operation) {
            return node;
        }
        match operation.as_str() {
            Some(name) if !Self::is_identity_text(name) => name,
            _ => text,
        }
    }

    /// The `node` URI of the declaration identity `operation`, the object
    /// `{"node": <string>, "package": <string>}`; `None` for any other value.
    #[implements("FR-120-AC-40")]
    pub(crate) fn declaration_node(operation: &Value) -> Option<&str> {
        let object = operation.as_object()?;
        match (object.get("node"), object.get("package"), object.len()) {
            (Some(Value::String(node)), Some(Value::String(_)), 2) if !node.is_empty() => {
                Some(node)
            }
            _ => None,
        }
    }

    /// Whether a written `operation` string is itself an identity text
    /// (FR-120): the JSON text of an object or of a string. Any other string is
    /// a name.
    #[implements("FR-120-AC-39")]
    pub(crate) fn is_identity_text(wire: &str) -> bool {
        matches!(wire.trim_start().bytes().next(), Some(b'{' | b'"'))
            && serde_json::from_str::<serde::de::IgnoredAny>(wire).is_ok()
    }

    /// The identity text `text` where it names something: `None` for the
    /// identity text of the empty name, which is no name (FR-120).
    #[ix_trace_rs::string_edge]
    #[implements("FR-120-AC-39")]
    pub(crate) fn admit_identity_text(text: String) -> Option<String> {
        (text != r#""""#).then_some(text)
    }

    /// A string as read from a written transition.
    pub(crate) fn from_wire(wire: String) -> Self {
        Self(wire)
    }

    /// The identity text this string names, by FR-120's reader rule: an
    /// identity text is that text, and a name is its JSON string.
    ///
    /// # Errors
    /// The JSON encoder's, for a name it cannot write.
    #[implements("FR-120-AC-39", "FR-120-AC-40")]
    pub(crate) fn into_identity_text(self) -> Result<String, serde_json::Error> {
        if Self::is_identity_text(&self.0) {
            Ok(self.0)
        } else {
            serde_json::to_string(&self.0)
        }
    }
}

/// The source operations of one checked package, by the `node` URI a written
/// transition names them with (FSpec FR-181's qualified name). It is the one
/// map from that URI back to the declaration identity text, which the writer
/// rule above inverts; a reader given the checked package restores a
/// transition through it before replay.
#[derive(Clone, Debug, Default)]
pub struct OperationIdentities {
    /// The identity text of each URI, `None` where two declarations of
    /// different packages share the URI and so name nothing alone.
    by_node: BTreeMap<String, Option<String>>,
    /// Whether the package is known: a URI no operation has is then refused.
    checked: bool,
}

/// Why a transition could not be restored against a checked package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OperationRestoreRefusal {
    /// The `operation` is a qualified-name URI no operation of the checked
    /// package has, or that names operations of two packages.
    UnknownOperation,
    /// The restored transition is not canonical.
    Invalid(InvalidModelTransition),
}

impl OperationIdentities {
    /// The operations whose declaration identity texts are `texts`. A text
    /// that is no declaration identity is not an operation of a package and
    /// is left out.
    pub fn from_identity_texts<'a>(texts: impl IntoIterator<Item = &'a str>) -> Self {
        let mut by_node = BTreeMap::new();
        for text in texts {
            let Ok(value) = serde_json::from_str::<Value>(text) else {
                continue;
            };
            let Some(node) = WrittenOperation::declaration_node(&value) else {
                continue;
            };
            by_node
                .entry(node.to_owned())
                .and_modify(|held: &mut Option<String>| {
                    if held.as_deref() != Some(text) {
                        *held = None;
                    }
                })
                .or_insert_with(|| Some(text.to_owned()));
        }
        Self {
            by_node,
            checked: true,
        }
    }

    /// The declaration identity text of the operation `uri` names; `None` for
    /// a URI no operation of the package has, or that two packages share.
    #[implements("FR-120-AC-40")]
    pub fn identity_text(&self, uri: &str) -> Option<&str> {
        self.by_node.get(uri)?.as_deref()
    }

    /// `transition` with an operation read as the name `uri` restored to the
    /// declaration identity text of the operation `uri` names. A name no
    /// operation has, and every other operation, is returned as read.
    ///
    /// # Errors
    /// [`OperationRestoreRefusal::UnknownOperation`] for a URI-shaped name (`ix://`) no
    /// operation of a checked package has; [`OperationRestoreRefusal::Invalid`] when the
    /// restored transition is not canonical. A package-less value refuses nothing.
    #[implements("FR-120-AC-40")]
    pub fn restore(
        &self,
        transition: ModelTransition,
    ) -> Result<ModelTransition, OperationRestoreRefusal> {
        let Ok(Value::String(name)) = serde_json::from_str::<Value>(transition.operation()) else {
            return Ok(transition);
        };
        let Some(identity) = self.identity_text(&name) else {
            return if self.checked && name.starts_with("ix://") {
                Err(OperationRestoreRefusal::UnknownOperation)
            } else {
                Ok(transition)
            };
        };
        ModelTransition::new(
            identity.to_owned(),
            transition.receiver().map(str::to_owned),
            transition.arguments().to_vec(),
            Limits::new(u64::MAX),
        )
        .map_err(OperationRestoreRefusal::Invalid)
    }
}

#[cfg(test)]
mod tests {
    use super::{OperationIdentities, OperationRestoreRefusal, WrittenOperation};
    use filament_semantic_value::model_transition::ModelTransition;
    use ix_trace_rs::trace;

    // The identity text, what every writer writes for it, and what every
    // reader reads back, all written by hand from FR-120.
    #[trace("TC-471", "FR-120-AC-39", "FR-120-AC-40")]
    #[test]
    fn the_written_operation_reads_back_as_its_identity_text() {
        for (identity, written) in [
            (r#"{"name":"tick"}"#, r#"{"name":"tick"}"#),
            (r#""tick""#, "tick"),
            (r#""Cell::set""#, "Cell::set"),
            (r#""true""#, "true"),
            (r#""{}""#, r#""{}""#),
            (r#""{\"node\":1}""#, r#""{\"node\":1}""#),
        ] {
            let spelled = WrittenOperation::of(identity);
            assert_eq!(spelled, WrittenOperation::from_wire(written.to_owned()));
            assert_eq!(spelled.into_identity_text().expect("text"), identity);
        }
    }

    // A declaration identity is written as its `node` URI, which a context-free
    // reader reads as that name.
    #[trace("TC-471", "FR-120-AC-39", "FR-120-AC-40")]
    #[test]
    fn a_declaration_identity_is_written_as_its_node_uri() {
        let declaration = r#"{"node":"ix://a/b/C/d","package":"a/b"}"#;
        let spelled = WrittenOperation::of(declaration);
        assert_eq!(
            spelled,
            WrittenOperation::from_wire("ix://a/b/C/d".to_owned())
        );
        assert_eq!(
            spelled.into_identity_text().expect("text"),
            r#""ix://a/b/C/d""#
        );
    }

    fn transition(operation: &str) -> ModelTransition {
        ModelTransition::new(
            operation.to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical transition")
    }

    // FR-120-AC-40: the checked package restores a URI to its declaration
    // identity text, refuses an `ix://` name it has no operation for or that
    // two packages share, and leaves any other name as read.
    #[trace("TC-471", "FR-120-AC-40")]
    #[test]
    fn the_package_restores_a_node_uri_to_its_declaration_identity() {
        let declaration = r#"{"node":"ix://a/b/C/d","package":"a/b"}"#;
        let package = OperationIdentities::from_identity_texts([declaration]);
        assert_eq!(
            package.restore(transition(r#""ix://a/b/C/d""#)),
            Ok(transition(declaration))
        );
        assert_eq!(
            package.restore(transition(r#""ix://a/b/C/e""#)),
            Err(OperationRestoreRefusal::UnknownOperation)
        );
        assert_eq!(
            package.restore(transition(r#""tick""#)),
            Ok(transition(r#""tick""#))
        );
        let shared = OperationIdentities::from_identity_texts([
            declaration,
            r#"{"node":"ix://a/b/C/d","package":"other"}"#,
        ]);
        assert_eq!(
            shared.restore(transition(r#""ix://a/b/C/d""#)),
            Err(OperationRestoreRefusal::UnknownOperation),
            "a URI two packages share names no operation alone"
        );
        assert_eq!(
            OperationIdentities::default().restore(transition(r#""ix://a/b/C/d""#)),
            Ok(transition(r#""ix://a/b/C/d""#)),
            "without a package nothing is refused"
        );
    }
}
