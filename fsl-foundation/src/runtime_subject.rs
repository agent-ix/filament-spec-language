// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-287's exact workflow-instance key, shared by native recording
//! requests, recording documents and results.
//!
//! Admission here checks only the closed value's shape. A nonempty authority
//! can still be foreign to a selected runtime binding. The original operation
//! separately checks that binding and the workflow's relationship to its
//! protocol; lexical key order establishes no causal order.

use alloc::{format, string::String, vec::Vec};
use core::fmt;

use filament_canonical::{AuthorityIdentity, FixedShape, ObjectIdentity};
use ix_trace_rs::implements;
use serde::ser::SerializeStruct;
use serde::{de, Deserialize, Deserializer, Serialize, Serializer};
use serde_json::Value;

/// The exact opaque runtime key of one workflow instance (FSpec FR-287).
///
/// The closed wire object is `{authority, kind, identity}`. Its kind is always
/// `workflow-instance`; its identity is a nonempty array of bytes, including
/// bytes that are not UTF-8. No component is generated or normalized.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct WorkflowInstanceKey {
    authority: AuthorityIdentity,
    kind: WorkflowInstanceKind,
    identity: ObjectIdentity,
}

impl Serialize for WorkflowInstanceKey {
    #[implements("FSpec-FR-287-AC-1", "FSpec-FR-287-AC-6")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut key = serializer.serialize_struct("WorkflowInstanceKey", 3)?;
        key.serialize_field("authority", self.authority())?;
        key.serialize_field("kind", &self.kind)?;
        key.serialize_field("identity", self.identity())?;
        key.end()
    }
}

impl FixedShape for WorkflowInstanceKey {
    // The custom serializer emits authority() as text and identity() as bytes,
    // rather than serializing the foreign identity wrappers themselves.
    const DEPTH: usize =
        filament_canonical::nest(&[<&str>::DEPTH, WorkflowInstanceKind::DEPTH, <&[u8]>::DEPTH]);
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct WorkflowInstanceKind;

impl WorkflowInstanceKind {
    const NAME: &'static str = "workflow-instance";

    fn read(value: &Value) -> Result<Self, WorkflowKeyReadError> {
        let text = value
            .as_str()
            .ok_or_else(|| error(WorkflowKeyCode::WrongValueKind, "/kind"))?;
        if text != Self::NAME {
            return Err(error(WorkflowKeyCode::WrongKind, "/kind"));
        }
        Ok(Self)
    }
}

impl Serialize for WorkflowInstanceKind {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(Self::NAME)
    }
}

impl FixedShape for WorkflowInstanceKind {
    const DEPTH: usize = <&str>::DEPTH;
}

/// A stable shape failure for a workflow-instance key.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WorkflowKeyCode {
    /// The key is not an object.
    ExpectedObject,
    /// A required member is absent.
    MissingMember,
    /// The object carries a member outside its closed shape.
    UnknownMember,
    /// A raw serialized object repeats a member.
    DuplicateMember,
    /// A member has the wrong JSON value kind.
    WrongValueKind,
    /// The authority text is empty.
    EmptyAuthority,
    /// The offered subject kind is not `workflow-instance`.
    WrongKind,
    /// The opaque identity contains no bytes.
    EmptyIdentity,
    /// An identity element is not an integer from 0 through 255.
    InvalidIdentityByte,
}

impl WorkflowKeyCode {
    /// This code's stable spelling, independent of diagnostic display text.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ExpectedObject => "expected-object",
            Self::MissingMember => "missing-member",
            Self::UnknownMember => "unknown-member",
            Self::DuplicateMember => "duplicate-member",
            Self::WrongValueKind => "wrong-value-kind",
            Self::EmptyAuthority => "empty-authority",
            Self::WrongKind => "wrong-kind",
            Self::EmptyIdentity => "empty-identity",
            Self::InvalidIdentityByte => "invalid-identity-byte",
        }
    }

    /// Every code this value's shape reader can produce.
    pub const fn all() -> &'static [Self] {
        &[
            Self::ExpectedObject,
            Self::MissingMember,
            Self::UnknownMember,
            Self::DuplicateMember,
            Self::WrongValueKind,
            Self::EmptyAuthority,
            Self::WrongKind,
            Self::EmptyIdentity,
            Self::InvalidIdentityByte,
        ]
    }

    /// Resolve a stable code spelling without inspecting an error message.
    pub fn from_code(code: &str) -> Option<Self> {
        Self::all()
            .iter()
            .copied()
            .find(|known| known.as_str() == code)
    }
}

impl fmt::Display for WorkflowKeyCode {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.as_str())
    }
}

/// A typed key-shape failure and its key-relative RFC 6901 member pointer.
///
/// The caller prefixes this pointer with its actual request, recording or
/// result member. Binding authority and workflow relationships are checked by
/// the original operation, outside this shape error.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{code} at {pointer}")]
pub struct WorkflowKeyReadError {
    code: WorkflowKeyCode,
    pointer: String,
}

impl WorkflowKeyReadError {
    /// The stable typed shape failure.
    pub fn code(&self) -> WorkflowKeyCode {
        self.code
    }

    /// The offending member's RFC 6901 pointer relative to this key.
    pub fn pointer(&self) -> &str {
        &self.pointer
    }
}

fn error(code: WorkflowKeyCode, pointer: &str) -> WorkflowKeyReadError {
    WorkflowKeyReadError {
        code,
        pointer: String::from(pointer),
    }
}

#[derive(Clone, Copy)]
enum KeyMember {
    Authority,
    Kind,
    Identity,
}

impl KeyMember {
    fn read(name: &str) -> Result<Self, WorkflowKeyReadError> {
        match name {
            "authority" => Ok(Self::Authority),
            "kind" => Ok(Self::Kind),
            "identity" => Ok(Self::Identity),
            _ => Err(error(
                WorkflowKeyCode::UnknownMember,
                &format!("/{}", name.replace('~', "~0").replace('/', "~1")),
            )),
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Authority => "authority",
            Self::Kind => "kind",
            Self::Identity => "identity",
        }
    }

    fn pointer(self) -> &'static str {
        match self {
            Self::Authority => "/authority",
            Self::Kind => "/kind",
            Self::Identity => "/identity",
        }
    }
}

fn required(value: Option<&Value>, member: KeyMember) -> Result<&Value, WorkflowKeyReadError> {
    value.ok_or_else(|| error(WorkflowKeyCode::MissingMember, member.pointer()))
}

#[implements("FSpec-FR-287-AC-2")]
fn admit_authority(authority: String) -> Result<AuthorityIdentity, WorkflowKeyReadError> {
    AuthorityIdentity::new(authority)
        .map_err(|_| error(WorkflowKeyCode::EmptyAuthority, "/authority"))
}

#[implements("FSpec-FR-287-AC-2")]
fn admit_identity(identity: Vec<u8>) -> Result<ObjectIdentity, WorkflowKeyReadError> {
    ObjectIdentity::new(identity).map_err(|_| error(WorkflowKeyCode::EmptyIdentity, "/identity"))
}

#[implements("FSpec-FR-287-AC-2", "FSpec-FR-287-AC-6")]
fn read_fields(
    authority: Option<&Value>,
    kind: Option<&Value>,
    identity: Option<&Value>,
) -> Result<WorkflowInstanceKey, WorkflowKeyReadError> {
    let authority = required(authority, KeyMember::Authority)?
        .as_str()
        .ok_or_else(|| error(WorkflowKeyCode::WrongValueKind, "/authority"))?;
    let authority = admit_authority(String::from(authority))?;
    let kind = WorkflowInstanceKind::read(required(kind, KeyMember::Kind)?)?;
    let identity = required(identity, KeyMember::Identity)?
        .as_array()
        .ok_or_else(|| error(WorkflowKeyCode::WrongValueKind, "/identity"))?;
    let mut bytes = Vec::with_capacity(identity.len());
    for (index, byte) in identity.iter().enumerate() {
        let byte = byte
            .as_u64()
            .and_then(|value| u8::try_from(value).ok())
            .ok_or_else(|| {
                error(
                    WorkflowKeyCode::InvalidIdentityByte,
                    &format!("/identity/{index}"),
                )
            })?;
        bytes.push(byte);
    }
    Ok(WorkflowInstanceKey {
        authority,
        kind,
        identity: admit_identity(bytes)?,
    })
}

impl WorkflowInstanceKey {
    /// Retain a caller's exact authority and opaque bytes, checking nonemptiness.
    ///
    /// This establishes key shape, not authority to bind the key to a protocol.
    ///
    /// # Errors
    /// An empty authority or opaque identity, in that order.
    #[implements("FSpec-FR-287-AC-2", "FSpec-FR-287-AC-6")]
    pub fn try_new(authority: String, identity: Vec<u8>) -> Result<Self, WorkflowKeyReadError> {
        let authority = admit_authority(authority)?;
        let identity = admit_identity(identity)?;
        Ok(Self {
            authority,
            kind: WorkflowInstanceKind,
            identity,
        })
    }

    /// Read the same closed key from an already parsed JSON value.
    ///
    /// JSON values retain only one value per member. Raw input must be read by
    /// this type's duplicate-rejecting Serde decoder or an enclosing strict
    /// decoder before using this entry point.
    ///
    /// # Errors
    /// The first shape failure with a key-relative member pointer.
    #[implements("FSpec-FR-287-AC-2", "FSpec-FR-287-AC-6")]
    pub fn read(value: &Value) -> Result<Self, WorkflowKeyReadError> {
        let object = value
            .as_object()
            .ok_or_else(|| error(WorkflowKeyCode::ExpectedObject, ""))?;
        for name in object.keys() {
            KeyMember::read(name)?;
        }
        read_fields(
            object.get(KeyMember::Authority.name()),
            object.get(KeyMember::Kind.name()),
            object.get(KeyMember::Identity.name()),
        )
    }

    /// The authority's exact text without trimming or normalization.
    pub fn authority(&self) -> &str {
        self.authority.as_str()
    }

    /// The fixed workflow-instance discriminator.
    pub fn kind(&self) -> &'static str {
        WorkflowInstanceKind::NAME
    }

    /// The authority's original opaque bytes, including non-UTF-8 values.
    pub fn identity(&self) -> &[u8] {
        self.identity.as_bytes()
    }
}

impl<'de> Deserialize<'de> for WorkflowInstanceKey {
    #[implements("FSpec-FR-287-AC-2", "FSpec-FR-287-AC-6")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        struct Key;

        impl<'de> de::Visitor<'de> for Key {
            type Value = WorkflowInstanceKey;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("a closed workflow-instance key object")
            }

            fn visit_map<A: de::MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut authority = None;
                let mut kind = None;
                let mut identity = None;
                while let Some(name) = map.next_key::<String>()? {
                    let member = KeyMember::read(&name).map_err(de::Error::custom)?;
                    let slot = match member {
                        KeyMember::Authority => &mut authority,
                        KeyMember::Kind => &mut kind,
                        KeyMember::Identity => &mut identity,
                    };
                    if slot.is_some() {
                        return Err(de::Error::custom(error(
                            WorkflowKeyCode::DuplicateMember,
                            member.pointer(),
                        )));
                    }
                    *slot = Some(map.next_value::<Value>()?);
                }
                read_fields(authority.as_ref(), kind.as_ref(), identity.as_ref())
                    .map_err(de::Error::custom)
            }
        }

        decoder.deserialize_map(Key)
    }
}

#[cfg(test)]
mod tests {
    use alloc::{vec, vec::Vec};
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::*;

    fn wire() -> Value {
        json!({"authority":"runtime/a","kind":"workflow-instance","identity":[0,255,128]})
    }

    #[test]
    #[trace("FSpec-FR-287-AC-1", "FSpec-FR-287-AC-6")]
    fn workflow_key_preserves_non_utf8_bytes_on_both_read_paths_and_the_writer() {
        let key = WorkflowInstanceKey::try_new(String::from("runtime/a"), vec![0, 255, 128])
            .expect("explicit opaque identity admits");
        assert_eq!(key.authority(), "runtime/a");
        assert_eq!(key.kind(), "workflow-instance");
        assert_eq!(key.identity(), &[0, 255, 128]);
        let value = serde_json::to_value(&key).expect("the shared key serializes");
        assert_eq!(value, wire());
        assert_eq!(WorkflowInstanceKey::read(&value).expect("typed read"), key);
        assert_eq!(
            serde_json::from_slice::<WorkflowInstanceKey>(
                &serde_json::to_vec(&key).expect("the shared writer produces bytes")
            )
            .expect("the same type reads its writer"),
            key
        );
    }

    #[test]
    #[trace("FSpec-FR-287-AC-1", "FSpec-FR-287-AC-5", "FSpec-FR-287-AC-6")]
    fn workflow_key_comparison_retains_exact_authority_and_byte_tuple_order() {
        let key = |authority: &str, bytes: &[u8]| {
            WorkflowInstanceKey::try_new(String::from(authority), bytes.to_vec())
                .expect("the explicit tuple is named")
        };
        let expected = vec![
            key("runtime/A", &[255]),
            key("runtime/a", &[0]),
            key("runtime/a", &[0, 255]),
            key("runtime/a", &[1]),
        ];
        let mut permuted = expected.clone();
        permuted.reverse();
        permuted.sort();
        assert_eq!(permuted, expected);
        assert_ne!(key("runtime/a", &[0]), key("runtime/a", &[0, 0]));
        assert_ne!(key("runtime/a", &[0]), key(" runtime/a", &[0]));
        assert_ne!(key("é", &[0]), key("e\u{301}", &[0]));
        let foreign =
            json!({"authority":"another-runtime","kind":"workflow-instance","identity":[0]});
        assert_eq!(
            WorkflowInstanceKey::read(&foreign).expect("shape does not prove selected authority"),
            key("another-runtime", &[0])
        );
        let mut wrong_kind = wire();
        wrong_kind["kind"] = json!("business-effect");
        let error =
            WorkflowInstanceKey::read(&wrong_kind).expect_err("a different kind is refused");
        assert_eq!(error.code(), WorkflowKeyCode::WrongKind);
        assert_eq!(error.pointer(), "/kind");
    }

    #[test]
    #[trace("FSpec-FR-287-AC-2", "FSpec-FR-287-AC-6")]
    fn workflow_key_construction_refuses_absence_without_a_default() {
        let error = WorkflowInstanceKey::try_new(String::new(), vec![0])
            .expect_err("the authority is required");
        assert_eq!(error.code(), WorkflowKeyCode::EmptyAuthority);
        assert_eq!(error.pointer(), "/authority");
        let error = WorkflowInstanceKey::try_new(String::from("runtime/a"), Vec::new())
            .expect_err("opaque identity must contain a byte");
        assert_eq!(error.code(), WorkflowKeyCode::EmptyIdentity);
        assert_eq!(error.pointer(), "/identity");
    }

    #[test]
    #[trace("FSpec-FR-287-AC-2", "FSpec-FR-287-AC-6")]
    fn workflow_key_closed_shape_refusals_agree_on_serde_and_typed_paths() {
        let mut cases = vec![
            (Value::Null, WorkflowKeyCode::ExpectedObject, ""),
            (json!("instance"), WorkflowKeyCode::ExpectedObject, ""),
            (json!([]), WorkflowKeyCode::ExpectedObject, ""),
            (
                json!(["runtime/a", "workflow-instance", [0]]),
                WorkflowKeyCode::ExpectedObject,
                "",
            ),
        ];
        for (member, replacement, code, pointer) in [
            (
                "authority",
                Value::Null,
                WorkflowKeyCode::WrongValueKind,
                "/authority",
            ),
            (
                "authority",
                json!(7),
                WorkflowKeyCode::WrongValueKind,
                "/authority",
            ),
            (
                "authority",
                json!(""),
                WorkflowKeyCode::EmptyAuthority,
                "/authority",
            ),
            (
                "kind",
                Value::Null,
                WorkflowKeyCode::WrongValueKind,
                "/kind",
            ),
            (
                "kind",
                json!(true),
                WorkflowKeyCode::WrongValueKind,
                "/kind",
            ),
            ("kind", json!(""), WorkflowKeyCode::WrongKind, "/kind"),
            (
                "kind",
                json!("role-instance"),
                WorkflowKeyCode::WrongKind,
                "/kind",
            ),
            (
                "identity",
                Value::Null,
                WorkflowKeyCode::WrongValueKind,
                "/identity",
            ),
            (
                "identity",
                json!("AP-A"),
                WorkflowKeyCode::WrongValueKind,
                "/identity",
            ),
            (
                "identity",
                json!({"bytes":[0]}),
                WorkflowKeyCode::WrongValueKind,
                "/identity",
            ),
            (
                "identity",
                json!([]),
                WorkflowKeyCode::EmptyIdentity,
                "/identity",
            ),
            (
                "identity",
                json!([-1]),
                WorkflowKeyCode::InvalidIdentityByte,
                "/identity/0",
            ),
            (
                "identity",
                json!([256]),
                WorkflowKeyCode::InvalidIdentityByte,
                "/identity/0",
            ),
            (
                "identity",
                json!([1.5]),
                WorkflowKeyCode::InvalidIdentityByte,
                "/identity/0",
            ),
            (
                "identity",
                json!([true]),
                WorkflowKeyCode::InvalidIdentityByte,
                "/identity/0",
            ),
            (
                "identity",
                json!([null]),
                WorkflowKeyCode::InvalidIdentityByte,
                "/identity/0",
            ),
            (
                "identity",
                json!([{}]),
                WorkflowKeyCode::InvalidIdentityByte,
                "/identity/0",
            ),
            (
                "identity",
                json!([[]]),
                WorkflowKeyCode::InvalidIdentityByte,
                "/identity/0",
            ),
            (
                "identity",
                json!([0, 255, 256]),
                WorkflowKeyCode::InvalidIdentityByte,
                "/identity/2",
            ),
        ] {
            let mut value = wire();
            value[member] = replacement;
            cases.push((value, code, pointer));
        }
        for (member, pointer) in [
            ("authority", "/authority"),
            ("kind", "/kind"),
            ("identity", "/identity"),
        ] {
            let mut value = wire();
            value
                .as_object_mut()
                .expect("the fixture is an object")
                .remove(member);
            cases.push((value, WorkflowKeyCode::MissingMember, pointer));
        }
        let mut extra = wire();
        extra["x/y~z"] = json!(0);
        cases.push((extra, WorkflowKeyCode::UnknownMember, "/x~1y~0z"));
        for (value, code, pointer) in cases {
            let error = WorkflowInstanceKey::read(&value).expect_err("the exact shape is invalid");
            assert_eq!(error.code(), code, "{value}");
            assert_eq!(error.pointer(), pointer, "{value}");
            assert!(
                serde_json::from_value::<WorkflowInstanceKey>(value.clone()).is_err(),
                "the shared Serde path must also refuse {value}"
            );
        }
    }

    #[test]
    #[trace("FSpec-FR-287-AC-2", "FSpec-FR-287-AC-6")]
    fn workflow_key_raw_serde_objects_refuse_duplicate_members() {
        for bytes in [
            br#"{"authority":"runtime/a","authority":"runtime/a","kind":"workflow-instance","identity":[0]}"#.as_slice(),
            br#"{"authority":"runtime/a","kind":"workflow-instance","kind":"workflow-instance","identity":[0]}"#.as_slice(),
            br#"{"authority":"runtime/a","kind":"workflow-instance","identity":[0],"identity":[0]}"#.as_slice(),
        ] {
            assert!(serde_json::from_slice::<WorkflowInstanceKey>(bytes).is_err());
        }
        for code in WorkflowKeyCode::all() {
            assert_eq!(WorkflowKeyCode::from_code(code.as_str()), Some(*code));
        }
        assert_eq!(WorkflowKeyCode::from_code("not-a-key-code"), None);
    }
}
