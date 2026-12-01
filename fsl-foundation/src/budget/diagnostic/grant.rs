// SPDX-License-Identifier: AGPL-3.0-or-later
//! The delivered FR-331 `LoadBufferingDiagnosticGrant`, owned at layer F.

use alloc::string::{String, ToString};
use filament_exact::{Cancel, ScalarLimits};
use ix_trace_rs::implements;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::DiagnosticBudget;

/// Explicit request-wide diagnostic policy; no member has an implicit default.
///
/// Work and retention belong to one [`DiagnosticBudget`] shared by the request.
/// Candidate counting alone starts again for each native expansion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DiagnosticGrant {
    /// Cumulative retained bytes, charged before retaining model/context data.
    pub retained_bytes: u64,
    /// The existing kernel scalar policy, with independent diagnostic work.
    pub scalar_limits: ScalarLimits,
    /// Candidate ceiling for each native expansion, including dependencies.
    pub max_candidates: u64,
}

impl DiagnosticGrant {
    /// Create this request's owner once, then share its clones across items.
    /// This constructs no model or producer context and charges no verdict.
    #[must_use]
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-78")]
    pub fn budget(self, request: &Cancel) -> DiagnosticBudget {
        DiagnosticBudget::new(self.retained_bytes, self.scalar_limits, request)
    }
}

impl Serialize for DiagnosticGrant {
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-78")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        GrantWire::from(*self).serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for DiagnosticGrant {
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-78")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        crate::serde_object::from_object::<D, GrantWire>(decoder).map(Self::from)
    }
}

/// One canonical U64String, never a rounded JSON number or signed integer.
#[derive(Clone, Copy)]
struct Count(u64);

impl Serialize for Count {
    #[implements("FSpec-FR-331-AC-78")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.0.to_string())
    }
}

impl<'de> Deserialize<'de> for Count {
    #[implements("FSpec-FR-331-AC-78")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let text = String::deserialize(decoder)?;
        let value = text.parse::<u64>().map_err(serde::de::Error::custom)?;
        if value.to_string() != text {
            return Err(serde::de::Error::custom("expected a canonical u64 string"));
        }
        Ok(Self(value))
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct GrantWire {
    retained_bytes: Count,
    #[serde(deserialize_with = "crate::serde_object::from_object")]
    scalar_limits: ScalarsWire,
    #[serde(deserialize_with = "crate::serde_object::from_object")]
    expansion_limits: ExpansionWire,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ExpansionWire {
    max_candidates: Count,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ScalarsWire {
    integer_bits: Count,
    decimal_digits: Count,
    scale_expansion: Count,
    text_input_bytes: Count,
    text_scalars: Count,
    normalized_scalars: Count,
    unit_edges: Count,
    value_occurrences: Count,
    work_units: Count,
    result_units: Count,
}

impl From<DiagnosticGrant> for GrantWire {
    #[implements("FSpec-FR-331-AC-78")]
    fn from(grant: DiagnosticGrant) -> Self {
        let limits = grant.scalar_limits;
        Self {
            retained_bytes: Count(grant.retained_bytes),
            scalar_limits: ScalarsWire {
                integer_bits: Count(limits.integer_bits),
                decimal_digits: Count(limits.decimal_digits),
                scale_expansion: Count(limits.scale_expansion),
                text_input_bytes: Count(limits.text_input_bytes),
                text_scalars: Count(limits.text_scalars),
                normalized_scalars: Count(limits.normalized_scalars),
                unit_edges: Count(limits.unit_edges),
                value_occurrences: Count(limits.value_occurrences),
                work_units: Count(limits.work_units),
                result_units: Count(limits.result_units),
            },
            expansion_limits: ExpansionWire {
                max_candidates: Count(grant.max_candidates),
            },
        }
    }
}

impl From<GrantWire> for DiagnosticGrant {
    #[implements("FSpec-FR-331-AC-78")]
    fn from(grant: GrantWire) -> Self {
        let limits = grant.scalar_limits;
        Self {
            retained_bytes: grant.retained_bytes.0,
            scalar_limits: ScalarLimits {
                integer_bits: limits.integer_bits.0,
                decimal_digits: limits.decimal_digits.0,
                scale_expansion: limits.scale_expansion.0,
                text_input_bytes: limits.text_input_bytes.0,
                text_scalars: limits.text_scalars.0,
                normalized_scalars: limits.normalized_scalars.0,
                unit_edges: limits.unit_edges.0,
                value_occurrences: limits.value_occurrences.0,
                work_units: limits.work_units.0,
                result_units: limits.result_units.0,
            },
            max_candidates: grant.expansion_limits.max_candidates.0,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    fn authored() -> Value {
        json!({
            "retained_bytes": "18446744073709551615",
            "scalar_limits": {
                "integer_bits": "0", "decimal_digits": "1", "scale_expansion": "2",
                "text_input_bytes": "3", "text_scalars": "4", "normalized_scalars": "5",
                "unit_edges": "6", "value_occurrences": "7", "work_units": "8",
                "result_units": "9007199254740993"
            },
            "expansion_limits": {"max_candidates": "0"}
        })
    }

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-78")]
    #[test]
    fn diagnostic_grant_reads_authored_exact_caps_and_builds_one_shared_owner() {
        let document = authored();
        let grant: DiagnosticGrant = serde_json::from_value(document.clone()).unwrap();
        assert_eq!(grant.retained_bytes, u64::MAX);
        assert_eq!(grant.scalar_limits.integer_bits, 0);
        assert_eq!(grant.scalar_limits.result_units, 9_007_199_254_740_993);
        assert_eq!(grant.max_candidates, 0);
        assert_eq!(serde_json::to_value(grant).unwrap(), document);
        let request = Cancel::new();
        let owner = grant.budget(&request);
        owner.retain(u64::MAX).unwrap();
        assert!(owner.clone().retain(1).is_err());
        assert_eq!(owner.usage().retained_bytes, u64::MAX);
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-78")]
    #[test]
    fn diagnostic_grant_refuses_missing_extra_noncanonical_and_positional_members() {
        let document = authored();
        let mut pointers = alloc::vec![
            "/retained_bytes".to_string(),
            "/expansion_limits/max_candidates".to_string()
        ];
        pointers.extend(
            document["scalar_limits"]
                .as_object()
                .unwrap()
                .keys()
                .map(|key| alloc::format!("/scalar_limits/{key}")),
        );
        for pointer in pointers {
            for bad in [
                json!(0),
                json!(null),
                json!(""),
                json!("-1"),
                json!("+1"),
                json!("01"),
                json!("18446744073709551616"),
            ] {
                let mut changed = document.clone();
                *changed.pointer_mut(&pointer).unwrap() = bad;
                assert!(
                    serde_json::from_value::<DiagnosticGrant>(changed).is_err(),
                    "{pointer}"
                );
            }
            let mut changed = document.clone();
            let (parent, key) = pointer.rsplit_once('/').unwrap();
            changed
                .pointer_mut(parent)
                .unwrap()
                .as_object_mut()
                .unwrap()
                .remove(key);
            assert!(
                serde_json::from_value::<DiagnosticGrant>(changed).is_err(),
                "{pointer}"
            );
        }
        for parent in ["", "/scalar_limits", "/expansion_limits"] {
            let mut changed = document.clone();
            changed
                .pointer_mut(parent)
                .unwrap()
                .as_object_mut()
                .unwrap()
                .insert("extra".into(), json!("0"));
            assert!(serde_json::from_value::<DiagnosticGrant>(changed).is_err());
            let mut changed = document.clone();
            let values: alloc::vec::Vec<_> = changed
                .pointer(parent)
                .unwrap()
                .as_object()
                .unwrap()
                .values()
                .cloned()
                .collect();
            *changed.pointer_mut(parent).unwrap() = json!(values);
            assert!(serde_json::from_value::<DiagnosticGrant>(changed).is_err());
        }
        assert!(serde_json::from_str::<DiagnosticGrant>(
            r#"{"retained_bytes":"0","retained_bytes":"1"}"#
        )
        .is_err());
    }
}
