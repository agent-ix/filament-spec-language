// SPDX-License-Identifier: AGPL-3.0-or-later
//! The pre-funded header members of a recording diagnostic.

use ix_trace_rs::implements;
use serde::Serialize;

/// The header field names, in the order a header holds their values.
#[doc(hidden)]
pub const FIELDS: &[&str] = &[
    "pointer",
    "locus",
    "resource",
    "bound",
    "actual",
    "value",
    "setting",
    "source",
    "stage",
    "invariant",
    "kind",
    "detail",
    "member",
    "path",
    "prefix",
    "line",
    "column",
    "offset",
    "requested",
    "item_index",
    "consumed",
    "native_form",
];

/// The members are held on the heap: an item diagnostic is moved by value
/// through the public analyze entry, which has a 512 KiB stack.
#[derive(Clone, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub struct RecordingHeaderDetail {
    #[doc(hidden)]
    pub values: Vec<RecordingHeaderValue>,
    #[doc(hidden)]
    pub used: u32,
}
#[derive(Clone, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub struct RecordingHeaderValue {
    #[doc(hidden)]
    pub text: String,
    #[doc(hidden)]
    pub scalar: RecordingHeaderScalar,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub enum RecordingHeaderScalar {
    Text,
    Unsigned(u128),
    Signed(i128),
    Bool(bool),
    Null,
    Static(&'static str),
}
impl Serialize for RecordingHeaderScalar {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Unsigned(value) => serializer.serialize_u128(*value),
            Self::Signed(value) => serializer.serialize_i128(*value),
            Self::Bool(value) => serializer.serialize_bool(*value),
            Self::Null => serializer.serialize_none(),
            Self::Static(value) => serializer.serialize_str(value),
            Self::Text => Err(serde::ser::Error::custom(
                "recording text uses its funded buffer",
            )),
        }
    }
}
impl Serialize for RecordingHeaderDetail {
    #[implements("FR-621-AC-42")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(self.used.count_ones() as usize))?;
        for (at, field) in FIELDS.iter().enumerate() {
            let bit = u32::try_from(at).unwrap_or(u32::MAX);
            if self.used.checked_shr(bit).unwrap_or(0) & 1 == 0 {
                continue;
            }
            let value = self
                .values
                .get(at)
                .ok_or_else(|| serde::ser::Error::custom("recording header field has no value"))?;
            match value.scalar {
                RecordingHeaderScalar::Text => map.serialize_entry(field, &value.text)?,
                _ => map.serialize_entry(field, &value.scalar)?,
            }
        }
        map.end()
    }
}
