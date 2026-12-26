// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-418's DBM entry (`DbmBound`), which the zone certificate's zones
//! and LU bounds and FR-331's task-search evidence zones all carry.

use filament_exact::Integer;
use serde_json::{json, Value};

use super::{closed_object, member, WireDefect, WireDefectKind};

/// The spelling of an absent bound.
pub(crate) const INFINITY: &str = "infinity";

/// One DBM entry: `"infinity"`, or `{bound, strict}` with a canonical integer
/// string.
#[derive(Debug, Eq, PartialEq)]
pub struct DbmBound(pub Option<(Integer, bool)>);

impl DbmBound {
    /// The finite entry's members.
    pub const MEMBERS: [&'static str; 2] = ["bound", "strict"];

    /// The written entry, its bound spelled under the caller's bounds.
    ///
    /// # Errors
    /// The kernel stop when the bound or its spelling exceeds a bound.
    pub fn value(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Value, filament_exact::Stop> {
        Ok(match &self.0 {
            Some((bound, strict)) => {
                let bound = bound.to_decimal_text(bounds, storage)?;
                json!({"bound": bound.as_str(), "strict": strict})
            }
            None => json!(INFINITY),
        })
    }

    /// The entry `value` holds, its bound read under the caller's bounds.
    ///
    /// # Errors
    /// The outer error is the kernel stop the bound's read raised; the inner
    /// one is the [`WireDefect`] naming the member at fault.
    #[ix_trace_rs::string_edge]
    pub fn read(
        value: &Value,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Result<Self, WireDefect>, filament_exact::Stop> {
        if value.as_str() == Some(INFINITY) {
            return Ok(Ok(Self(None)));
        }
        let map = match closed_object(value, &Self::MEMBERS, &[]) {
            Ok(map) => map,
            Err(defect) => return Ok(Err(defect)),
        };
        let text = match member(map, "bound").map(Value::as_str) {
            Ok(Some(text)) => text,
            Ok(None) => return Ok(Err(WireDefect::new("/bound", WireDefectKind::WrongKind))),
            Err(defect) => return Ok(Err(defect)),
        };
        let Some(bound) =
            fsl_foundation::identity_text::WireLimits::new(bounds, storage).parse_integer(text)?
        else {
            return Ok(Err(WireDefect::new("/bound", WireDefectKind::Invalid)));
        };
        let strict = match member(map, "strict").map(Value::as_bool) {
            Ok(Some(strict)) => strict,
            Ok(None) => return Ok(Err(WireDefect::new("/strict", WireDefectKind::WrongKind))),
            Err(defect) => return Ok(Err(defect)),
        };
        Ok(Ok(Self(Some((bound, strict)))))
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
        let (bounds, storage) = crate::shared_wire::serde_context();
        for (entry, written) in [
            (DbmBound(None), json!("infinity")),
            (
                DbmBound(Some((Integer::from(-4_i64), true))),
                json!({"bound": "-4", "strict": true}),
            ),
        ] {
            assert_eq!(entry.value(bounds, storage).unwrap(), written);
            assert_eq!(
                DbmBound::read(&written, bounds, storage).unwrap(),
                Ok(entry)
            );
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
                DbmBound::read(&value, bounds, storage).unwrap(),
                Err(WireDefect {
                    pointer: pointer.to_owned(),
                    kind
                }),
                "{value}"
            );
        }
    }
}
