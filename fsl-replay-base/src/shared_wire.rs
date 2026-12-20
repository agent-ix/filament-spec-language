// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-037's FSL wire module: the one declared type of each value more than
//! one format writes and reads (FSpec FR-331's State locus, FR-181's source
//! transition identity, FR-418's DBM entry and the checked-package v2
//! `Rational` object).
//!
//! Each type has one `Serialize` writer and one strict `read`, which names the
//! member at fault and why. Each format maps that [`WireDefect`] to its own
//! refusal codes, and runs its own ordered member checks over the type's
//! `MEMBERS` first where its refusal order is specified.

pub(crate) mod clock_place;
mod dbm;
pub mod diagnostic;
mod diagnostic_measure;
mod located_reason;
mod locus;
pub mod model_step;
pub mod node_id_text;
mod rational;
pub mod request_clocks;
mod state;
mod transition;
pub(crate) use transition::typed::typed_value;
pub(crate) mod wire_values;

/// The length of `value`'s JSON encoding, counted without building it.
#[implements("FR-072-AC-5")]
pub(crate) fn encoded_bytes(value: &serde_json::Value) -> usize {
    struct Count(usize);
    impl std::io::Write for Count {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.0 = self.0.saturating_add(bytes.len());
            Ok(bytes.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let mut count = Count(0);
    // The sink admits every write and a `Value`'s keys are strings.
    serde_json::to_writer(&mut count, value).map_or(usize::MAX, |()| count.0)
}

/// The authority label of a position that carries a record sample.
#[doc(hidden)]
pub const SAMPLE_AUTHORITY: &str = "record-sample";

use ix_trace_rs::implements;
use serde::de::{Deserializer, Error as _, MapAccess, Visitor};
use serde_json::{Map, Value};

pub use dbm::DbmBound;
pub(crate) use dbm::INFINITY;
pub use diagnostic::{
    kernel_diagnostic_fields, kernel_diagnostic_pair, validate_diagnostic_context,
};
pub use diagnostic::{
    DiagnosticItemContext, DiagnosticProjectionError, DiagnosticReadContext, DiagnosticReadError,
    DiagnosticStreamReservation, DiagnosticWhere, RecordedDiagnosticCause,
    RecordedDiagnosticStream,
};
pub(crate) use diagnostic_measure::{
    measure_node as measure_diagnostic_node, Admission as DiagnosticNodeAdmission,
};
pub use located_reason::LocatedReason;
pub use locus::{WireLocus, WireNode, WireNodeExt};
#[doc(hidden)]
pub use rational::serde_context;
pub use rational::RationalObject;
pub(crate) use rational::{rational_of, whole_rational};
pub use state::{state_key_from_text, state_key_text, StateLocus};
#[doc(hidden)]
pub use transition::validate_protocol_value;
pub(crate) use transition::{identity_digits, write_reference_identities};
pub use transition::{identity_from_wire, identity_octets};
pub use transition::{
    protocol_send_record_wire, protocol_transition_wire, typed_value_wire, TransitionIdentity,
};
pub use transition::{
    protocol_send_record_wire_with_budget, protocol_transition_wire_with_budget,
    protocol_wire_from_native,
};
pub use transition::{task_source_transition_wire, TaskSourceTransitionWireError};
pub use wire_values::{StateGraphInstance, TaskTransitionWire};

/// The largest integer that RFC 8785 preserves exactly.
pub(crate) const MAX_SAFE_COUNT: u64 = (1 << 53) - 1;

/// The message of a count above [`MAX_SAFE_COUNT`].
pub(crate) const UNSAFE_COUNT: &str = "an accounting count exceeds the exact JSON integer range";

/// Write an FR-331 safe JSON count.
///
/// # Errors
/// Refuses a count above [`MAX_SAFE_COUNT`], and passes on the writer's error.
#[implements("FR-621-AC-38")]
pub(crate) fn write_safe_count<S: serde::Serializer>(
    value: u64,
    writer: S,
) -> Result<S::Ok, S::Error> {
    if value > MAX_SAFE_COUNT {
        return Err(serde::ser::Error::custom(UNSAFE_COUNT));
    }
    writer.serialize_u64(value)
}

/// Read an FR-331 safe JSON count.
///
/// # Errors
/// Refuses a count above [`MAX_SAFE_COUNT`], and passes on the reader's error.
#[implements("FR-621-AC-38")]
pub(crate) fn read_safe_count<'de, D: Deserializer<'de>>(reader: D) -> Result<u64, D::Error> {
    let value = <u64 as serde::Deserialize>::deserialize(reader)?;
    if value > MAX_SAFE_COUNT {
        return Err(D::Error::custom(UNSAFE_COUNT));
    }
    Ok(value)
}

/// Why a shared wire value is not one.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum WireDefectKind {
    /// A required member is absent.
    #[error("a required member is absent")]
    Missing,
    /// A member the value does not define.
    #[error("the member is not defined")]
    UnknownMember,
    /// The value is of another JSON kind.
    #[error("the value is of another JSON kind")]
    WrongKind,
    /// The value is of the right kind and is no canonical spelling.
    #[error("the value is no canonical spelling")]
    Invalid,
    /// A spelling the closed set does not list.
    #[error("the spelling is not listed")]
    UnknownVariant,
}

/// A shared wire value's refusal: the JSON pointer of the member at fault,
/// relative to the value, and why.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{kind} at `{pointer}`")]
pub struct WireDefect {
    /// The relative JSON pointer, empty for the value itself.
    pub pointer: String,
    /// Why.
    pub kind: WireDefectKind,
}

impl WireDefect {
    pub(crate) fn new(pointer: impl Into<String>, kind: WireDefectKind) -> Self {
        Self {
            pointer: pointer.into(),
            kind,
        }
    }
}

/// `value` as an object holding exactly the `required` members and any of the
/// `optional` ones.
pub(crate) fn closed_object<'v>(
    value: &'v Value,
    required: &[&str],
    optional: &[&str],
) -> Result<&'v Map<String, Value>, WireDefect> {
    closed_object_with(
        value,
        required,
        optional,
        &mut |_| Ok(()),
        &mut |name, kind| {
            Ok(WireDefect::new(
                name.map_or_else(String::new, |name| join_pointer(&["/"], Some(name))),
                kind,
            ))
        },
    )
}

/// Join unchanged pointer bases/literals and, separately, one raw member token.
/// The token is RFC6901 escaped once; the existing base is never respelled.
#[doc(hidden)]
#[implements("FR-941-AC-13")]
pub fn join_pointer(parts: &[&str], token: Option<&str>) -> String {
    let result: Result<String, std::convert::Infallible> = join_pointer_with(
        parts,
        token,
        &mut |_| Ok(()),
        &mut |bytes| Ok(String::with_capacity(bytes)),
        &mut || panic!("JSON pointer capacity overflow"),
    );
    match result {
        Ok(pointer) => pointer,
        Err(never) => match never {},
    }
}

/// The shared pointer spelling with admission before actual token scans,
/// output capacity and copies. Allocation ownership stays with the caller.
#[implements("FR-217-AC-11", "FR-895-AC-57")]
pub fn join_pointer_with<E>(
    parts: &[&str],
    token: Option<&str>,
    work: &mut impl FnMut(usize) -> Result<(), E>,
    reserve: &mut impl FnMut(usize) -> Result<String, E>,
    overflow: &mut impl FnMut() -> E,
) -> Result<String, E> {
    let mut bytes = 0usize;
    for part in parts {
        work(1)?;
        bytes = bytes.checked_add(part.len()).ok_or_else(&mut *overflow)?;
    }
    if let Some(token) = token {
        work(token.len())?;
        bytes = bytes.checked_add(token.len()).ok_or_else(&mut *overflow)?;
        for byte in token.as_bytes() {
            if matches!(*byte, b'/' | b'~') {
                bytes = bytes.checked_add(1).ok_or_else(&mut *overflow)?;
            }
        }
    }
    work(bytes)?;
    let mut pointer = reserve(bytes)?;
    for part in parts {
        pointer.push_str(part);
    }
    if let Some(token) = token {
        for ch in token.chars() {
            match ch {
                '/' => pointer.push_str("~1"),
                '~' => pointer.push_str("~0"),
                ch => pointer.push(ch),
            }
        }
    }
    Ok(pointer)
}

/// One closed-object validator; strict callers admit each lookup/scan and
/// construct their original diagnostic through their admitted pointer owner.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub(crate) fn closed_object_with<'v, E>(
    value: &'v Value,
    required: &[&str],
    optional: &[&str],
    work: &mut impl FnMut(usize) -> Result<(), E>,
    defect: &mut impl FnMut(Option<&str>, WireDefectKind) -> Result<E, E>,
) -> Result<&'v Map<String, Value>, E> {
    work(1)?;
    let Some(map) = value.as_object() else {
        return Err(defect(None, WireDefectKind::WrongKind)?);
    };
    let height = (usize::BITS - map.len().leading_zeros()) as usize;
    for name in required {
        work(
            name.len()
                .saturating_add(1)
                .saturating_mul(height.saturating_mul(2).saturating_add(1)),
        )?;
        if !map.contains_key(*name) {
            return Err(defect(Some(name), WireDefectKind::Missing)?);
        }
    }
    let mut names = map.keys();
    loop {
        work(1)?;
        let Some(name) = names.next() else {
            break;
        };
        work(
            name.len()
                .saturating_add(1)
                .saturating_mul(required.len().saturating_add(optional.len())),
        )?;
        if !required.contains(&name.as_str()) && !optional.contains(&name.as_str()) {
            return Err(defect(Some(name), WireDefectKind::UnknownMember)?);
        }
    }
    Ok(map)
}

pub(crate) fn member<'v>(map: &'v Map<String, Value>, name: &str) -> Result<&'v Value, WireDefect> {
    map.get(name)
        .ok_or_else(|| WireDefect::new(format!("/{name}"), WireDefectKind::Missing))
}

/// The object a deserializer holds, refusing a member written twice, which a
/// [`Value`] would silently keep once.
pub(crate) fn unique_object<'de, D: Deserializer<'de>>(decoder: D) -> Result<Value, D::Error> {
    struct Object;
    impl<'de> Visitor<'de> for Object {
        type Value = Value;

        fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str("an object")
        }

        fn visit_map<A: MapAccess<'de>>(self, mut access: A) -> Result<Value, A::Error> {
            let mut map = Map::new();
            while let Some((name, value)) = access.next_entry::<String, Value>()? {
                if map.contains_key(&name) {
                    return Err(A::Error::custom(format!("duplicate member `{name}`")));
                }
                map.insert(name, value);
            }
            Ok(Value::Object(map))
        }
    }
    decoder.deserialize_map(Object)
}

/// Any JSON value a deserializer holds, refusing a member written twice at
/// any depth, which a [`Value`] would silently keep once.
pub(crate) fn unique_value<'de, D: Deserializer<'de>>(decoder: D) -> Result<Value, D::Error> {
    use serde::de::{Deserialize, SeqAccess};
    struct Unique(Value);
    struct Walk;
    impl<'de> Visitor<'de> for Walk {
        type Value = Unique;

        fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str("a JSON value")
        }

        fn visit_bool<E>(self, value: bool) -> Result<Unique, E> {
            Ok(Unique(Value::Bool(value)))
        }

        fn visit_i64<E>(self, value: i64) -> Result<Unique, E> {
            Ok(Unique(value.into()))
        }

        fn visit_u64<E>(self, value: u64) -> Result<Unique, E> {
            Ok(Unique(value.into()))
        }

        fn visit_f64<E>(self, value: f64) -> Result<Unique, E> {
            Ok(Unique(
                serde_json::Number::from_f64(value).map_or(Value::Null, Value::Number),
            ))
        }

        fn visit_str<E>(self, value: &str) -> Result<Unique, E> {
            Ok(Unique(Value::String(value.to_owned())))
        }

        fn visit_string<E>(self, value: String) -> Result<Unique, E> {
            Ok(Unique(Value::String(value)))
        }

        fn visit_unit<E>(self) -> Result<Unique, E> {
            Ok(Unique(Value::Null))
        }

        fn visit_none<E>(self) -> Result<Unique, E> {
            Ok(Unique(Value::Null))
        }

        fn visit_seq<A: SeqAccess<'de>>(self, mut access: A) -> Result<Unique, A::Error> {
            let mut items = Vec::new();
            while let Some(Unique(item)) = access.next_element()? {
                items.push(item);
            }
            Ok(Unique(Value::Array(items)))
        }

        fn visit_map<A: MapAccess<'de>>(self, mut access: A) -> Result<Unique, A::Error> {
            let mut map = Map::new();
            while let Some((name, Unique(value))) = access.next_entry::<String, Unique>()? {
                if map.contains_key(&name) {
                    return Err(A::Error::custom(format!("duplicate member `{name}`")));
                }
                map.insert(name, value);
            }
            Ok(Unique(Value::Object(map)))
        }
    }
    impl<'de> Deserialize<'de> for Unique {
        fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
            decoder.deserialize_any(Walk)
        }
    }
    Unique::deserialize(decoder).map(|Unique(value)| value)
}
