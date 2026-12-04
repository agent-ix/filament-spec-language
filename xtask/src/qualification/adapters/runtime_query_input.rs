// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent raw constructor axes for the FR-1060 closed-population query.

use std::fmt;

use filament_observation::authority::query;
use filament_observation::Identity;
use ix_trace_rs::implements;
use serde::de::{self, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer};

/// The actual owner selection, decoded once from positional constructor inputs.
/// No parallel trusted selection representation is retained or exposed.
pub(super) struct QuerySelectionInput(pub query::Selection);

impl<'de> Deserialize<'de> for QuerySelectionInput {
    #[implements("FR-1060-AC-3", "FR-1060-AC-4", "FR-1060-AC-5")]
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Constructor;
        impl<'de> Visitor<'de> for Constructor {
            type Value = QuerySelectionInput;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("the 21 independent query constructor arguments")
            }

            #[implements("FR-1060-AC-3", "FR-1060-AC-4", "FR-1060-AC-5")]
            fn visit_seq<A: SeqAccess<'de>>(
                self,
                mut sequence: A,
            ) -> Result<Self::Value, A::Error> {
                fn next<'de, A: SeqAccess<'de>, T: Deserialize<'de>>(
                    sequence: &mut A,
                    position: usize,
                ) -> Result<T, A::Error> {
                    sequence.next_element()?.ok_or_else(|| {
                        de::Error::invalid_length(position, &"21 complete query axes")
                    })
                }
                let lineage: String = next(&mut sequence, 0)?;
                let bundle: String = next(&mut sequence, 1)?;
                let revision: u64 = next(&mut sequence, 2)?;
                let population_component: String = next(&mut sequence, 3)?;
                let position: String = next(&mut sequence, 4)?;
                let progress: String = next(&mut sequence, 5)?;
                let closure: String = next(&mut sequence, 6)?;
                let completeness: String = next(&mut sequence, 7)?;
                let capture: Option<String> = next(&mut sequence, 8)?;
                let activation: Option<String> = next(&mut sequence, 9)?;
                let population: String = next(&mut sequence, 10)?;
                let scope: String = next(&mut sequence, 11)?;
                let membership: String = next(&mut sequence, 12)?;
                let relationship: String = next(&mut sequence, 13)?;
                let endpoint: String = next(&mut sequence, 14)?;
                let endpoint = match endpoint.as_str() {
                    "source" => query::RootEndpoint::Source,
                    "target" => query::RootEndpoint::Target,
                    _ => return Err(de::Error::custom("expected source or target root endpoint")),
                };
                let root_kind: Vec<u8> = next(&mut sequence, 15)?;
                let grouping: Vec<u8> = next(&mut sequence, 16)?;
                let effect_kind: Vec<u8> = next(&mut sequence, 17)?;
                let signal: String = next(&mut sequence, 18)?;
                let duplicates: String = next(&mut sequence, 19)?;
                let duplicates = match duplicates.as_str() {
                    "effect-identity-deduplicating" => {
                        query::DuplicatePolicy::EffectIdentityDeduplicating
                    }
                    "occurrence-preserving" => query::DuplicatePolicy::OccurrencePreserving,
                    _ => return Err(de::Error::custom("unknown owner duplicate policy")),
                };
                let (operation, identity, predicate): (String, String, String) =
                    next(&mut sequence, 20)?;
                if operation != "count" || predicate != "all" {
                    return Err(de::Error::custom(
                        "this fixture requires the owner's count/all query plan",
                    ));
                }
                if sequence.next_element::<de::IgnoredAny>()?.is_some() {
                    return Err(de::Error::invalid_length(22, &"21 complete query axes"));
                }
                Ok(QuerySelectionInput(query::Selection::new(
                    Identity::new(lineage),
                    Identity::new(bundle),
                    revision,
                    Identity::new(population_component),
                    Identity::new(position),
                    Identity::new(progress),
                    Identity::new(closure),
                    Identity::new(completeness),
                    capture.map(Identity::new),
                    activation.map(Identity::new),
                    Identity::new(population),
                    Identity::new(scope),
                    Identity::new(membership),
                    Identity::new(relationship),
                    endpoint,
                    root_kind,
                    grouping,
                    effect_kind,
                    Identity::new(signal),
                    duplicates,
                    query::QueryPlan::Count {
                        identity: Identity::new(identity),
                        predicate: query::Predicate::All,
                    },
                )))
            }
        }
        deserializer.deserialize_seq(Constructor)
    }
}

#[cfg(test)]
mod tests {
    use super::QuerySelectionInput;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    fn axes() -> Value {
        json!([
            "lineage",
            "bundle",
            1,
            "population-component",
            "position",
            "progress",
            "closure",
            "completeness",
            "capture",
            "activation",
            "population",
            "scope",
            "membership",
            "relationship",
            "source",
            [1],
            [2],
            [3],
            "signal",
            "occurrence-preserving",
            ["count", "query-plan", "all"]
        ])
    }

    #[test]
    #[trace("FR-1060-AC-3", "FR-1060-AC-4")]
    fn every_original_query_axis_remains_independent() {
        let original: QuerySelectionInput = serde_json::from_value(axes()).unwrap();
        for axis in 0..21 {
            let mut changed = axes();
            changed[axis] = match axis {
                2 => json!(2),
                8 | 9 => Value::Null,
                14 => json!("target"),
                15..=17 => json!([9]),
                19 => json!("effect-identity-deduplicating"),
                20 => json!(["count", "another-plan", "all"]),
                _ => json!("foreign-axis"),
            };
            let changed: QuerySelectionInput = serde_json::from_value(changed).unwrap();
            assert_ne!(original.0, changed.0, "axis {axis}");
        }
    }

    #[test]
    #[trace("FR-1060-AC-5")]
    fn omitted_extra_or_unsupported_constructor_axes_are_ingress_failures() {
        let mut missing = axes();
        missing.as_array_mut().unwrap().pop();
        assert!(serde_json::from_value::<QuerySelectionInput>(missing).is_err());
        let mut extra = axes();
        extra.as_array_mut().unwrap().push(Value::Null);
        assert!(serde_json::from_value::<QuerySelectionInput>(extra).is_err());
        let mut unsupported = axes();
        unsupported[20] = json!(["count", "query-plan", "invented-predicate"]);
        assert!(serde_json::from_value::<QuerySelectionInput>(unsupported).is_err());
    }
}
