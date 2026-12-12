// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-418's DBM entry (`DbmBound`), which the zone certificate's zones
//! and LU bounds and FR-331's task-search evidence zones all carry.

use crate::reference_codec::ReferenceScopeExt as _;
use filament_exact::Integer;
use serde_json::{json, Value};

use super::{closed_object, member, WireDefect, WireDefectKind};

/// The spelling of an absent bound.
const INFINITY: &str = "infinity";

/// One DBM entry: `"infinity"`, or `{bound, strict}` with a canonical integer
/// string.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DbmBound(pub Option<(Integer, bool)>);

impl DbmBound {

    /// The finite entry's members.
    pub const MEMBERS: [&'static str; 2] = ["bound", "strict"];

    /// The written entry.
    pub fn value(&self) -> Value {
        match &self.0 {
            Some((bound, strict)) => json!({"bound": bound.to_string(), "strict": strict}),
            None => json!(INFINITY),
        }
    }

    /// The entry `value` holds.
    ///
    /// # Errors
    /// [`WireDefect`] naming the member at fault.
    #[ix_trace_rs::string_edge]
    pub fn read(value: &Value) -> Result<Self, WireDefect> {
        if value.as_str() == Some(INFINITY) {
            return Ok(Self(None));
        }
        let map = closed_object(value, &Self::MEMBERS, &[])?;
        let bound = member(map, "bound")?
            .as_str()
            .ok_or_else(|| WireDefect::new("/bound", WireDefectKind::WrongKind))?
            .parse::<Integer>()
            .map_err(|_| WireDefect::new("/bound", WireDefectKind::Invalid))?;
        let strict = member(map, "strict")?
            .as_bool()
            .ok_or_else(|| WireDefect::new("/strict", WireDefectKind::WrongKind))?;
        Ok(Self(Some((bound, strict))))
    }
}

/// Internal operations on [`DbmBound`] used by higher replay layers.
#[doc(hidden)]
pub trait DbmBoundExt: Sized {
    fn value_with(
        bound: Option<(&Integer, bool)>,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, crate::reference_codec::ReferenceCodecError>;
    fn read_with<E: From<crate::reference_codec::ReferenceCodecError>>(
        value: &Value,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
        shape: impl Fn(WireDefect) -> E,
    ) -> Result<Self, E>;
}

impl DbmBoundExt for DbmBound {
    fn value_with(
        bound: Option<(&Integer, bool)>,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
    ) -> Result<Value, crate::reference_codec::ReferenceCodecError> {
        resources.resource_work(1)?;
        let Some((bound, strict)) = bound else {
            return Ok(Value::String(resources.resource_text(INFINITY)?));
        };
        let mut map = serde_json::Map::new();
        let text = resources.resource_member("bound", |r| r.resource_decimal(bound))?;
        resources.resource_put(&mut map, "bound", Value::String(text))?;
        resources.resource_put(&mut map, "strict", Value::Bool(strict))?;
        Ok(Value::Object(map))
    }
    fn read_with<E: From<crate::reference_codec::ReferenceCodecError>>(
        value: &Value,
        resources: &mut crate::reference_codec::ReferenceScope<'_, '_, '_, '_>,
        shape: impl Fn(WireDefect) -> E,
    ) -> Result<Self, E> {
        resources.resource_work(1)?;
        if let Some(text) = value.as_str() {
            resources.resource_work(text.len().max(INFINITY.len()))?;
            if text == INFINITY {
                return Ok(Self(None));
            }
        }
        if let Some(map) = value.as_object() {
            for name in map.keys() {
                let work = name
                    .len()
                    .checked_mul(Self::MEMBERS.len())
                    .ok_or_else(|| resources.resource_overflow())?;
                resources.resource_work(work)?;
            }
        }
        let map = closed_object(value, &Self::MEMBERS, &[]).map_err(&shape)?;
        let bound = resources.resource_member("bound", |resources| {
            let text = member(map, "bound")
                .map_err(&shape)?
                .as_str()
                .ok_or_else(|| shape(WireDefect::new("/bound", WireDefectKind::WrongKind)))?;
            resources
                .resource_integer(text)?
                .ok_or_else(|| shape(WireDefect::new("/bound", WireDefectKind::Invalid)))
        })?;
        resources.resource_work(1)?;
        let strict = member(map, "strict")
            .map_err(&shape)?
            .as_bool()
            .ok_or_else(|| shape(WireDefect::new("/strict", WireDefectKind::WrongKind)))?;
        Ok(Self(Some((bound, strict))))
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::Integer;
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::DbmBound;
    use crate::shared_wire::{WireDefect, WireDefectKind};

    // FSpec FR-418 `DbmBound`: an `IntegerString` bound with its strictness,
    // or `infinity`.
    #[trace("FSpec-FR-418")]
    #[test]
    fn a_dbm_entry_is_infinity_or_a_canonical_bound() {
        for (entry, written) in [
            (DbmBound(None), json!("infinity")),
            (
                DbmBound(Some((Integer::from(-4_i64), true))),
                json!({"bound": "-4", "strict": true}),
            ),
        ] {
            assert_eq!(entry.value(), written);
            assert_eq!(DbmBound::read(&written), Ok(entry));
        }
        for (value, pointer, kind) in [
            (json!("inf"), "", WireDefectKind::WrongKind),
            (json!({"bound": "0"}), "/strict", WireDefectKind::Missing),
            (
                json!({"bound": 0, "strict": false}),
                "/bound",
                WireDefectKind::WrongKind,
            ),
            (
                json!({"bound": "01", "strict": false}),
                "/bound",
                WireDefectKind::Invalid,
            ),
            (
                json!({"bound": "-0", "strict": false}),
                "/bound",
                WireDefectKind::Invalid,
            ),
            (
                json!({"bound": "0", "strict": 0}),
                "/strict",
                WireDefectKind::WrongKind,
            ),
        ] {
            assert_eq!(
                DbmBound::read(&value),
                Err(WireDefect {
                    pointer: pointer.to_owned(),
                    kind
                }),
                "{value}"
            );
        }
    }
}
