// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recorded compensation attempt evidence shared by result writers and readers.

use ix_trace_rs::implements;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// One distinct compensation attempt's original observation and FR-236 label.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConformanceAttemptOutcomeOutput {
    /// Index of the original admitted compensation-attempt observation.
    pub observation: usize,
    /// The original attempt label, independently of later recovery state.
    #[serde(
        serialize_with = "serialize_outcome",
        deserialize_with = "deserialize_outcome"
    )]
    pub outcome: String,
}

impl ConformanceAttemptOutcomeOutput {
    /// Whether a spelling belongs to the closed FR-236 attempt outcome set.
    #[implements("FR-990-AC-18")]
    pub fn is_valid_outcome(outcome: &str) -> bool {
        matches!(outcome, "successful" | "failed" | "timed-out" | "pending")
    }
}

#[implements("FR-990-AC-18")]
fn serialize_outcome<S: Serializer>(outcome: &str, serializer: S) -> Result<S::Ok, S::Error> {
    if !ConformanceAttemptOutcomeOutput::is_valid_outcome(outcome) {
        return Err(serde::ser::Error::custom("invalid FR-236 attempt outcome"));
    }
    serializer.serialize_str(outcome)
}

#[implements("FR-990-AC-18")]
fn deserialize_outcome<'de, D: Deserializer<'de>>(deserializer: D) -> Result<String, D::Error> {
    let outcome = String::deserialize(deserializer)?;
    if !ConformanceAttemptOutcomeOutput::is_valid_outcome(&outcome) {
        return Err(serde::de::Error::custom("invalid FR-236 attempt outcome"));
    }
    Ok(outcome)
}

#[cfg(test)]
mod tests {
    use super::ConformanceAttemptOutcomeOutput;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[trace("FR-990-AC-17", "FR-990-AC-18")]
    #[test]
    fn admitted_attempt_labels_keep_their_observation_and_exact_spelling() {
        for outcome in ["successful", "failed", "timed-out", "pending"] {
            let wire = json!({"observation": 7, "outcome": outcome});
            let row: ConformanceAttemptOutcomeOutput =
                serde_json::from_value(wire.clone()).expect("FR-236 attempt label");
            assert_eq!(row.observation, 7);
            assert_eq!(row.outcome, outcome);
            assert_eq!(
                serde_json::to_value(row).expect("valid attempt serializes"),
                wire
            );
        }
    }

    #[trace("FR-990-AC-18")]
    #[test]
    fn attempt_evidence_rejects_non_attempt_labels_on_read_and_write() {
        for outcome in [
            "recovered",
            "partially-recovered",
            "untriggered",
            "Successful",
            "",
        ] {
            let wire = json!({"observation": 0, "outcome": outcome});
            assert!(serde_json::from_value::<ConformanceAttemptOutcomeOutput>(wire).is_err());
            let row = ConformanceAttemptOutcomeOutput {
                observation: 0,
                outcome: outcome.to_owned(),
            };
            assert!(serde_json::to_value(row).is_err());
        }
    }

    #[trace("FR-990-AC-18")]
    #[test]
    fn attempt_evidence_requires_closed_members_and_an_unsigned_observation_index() {
        for wire in [
            json!({"outcome":"failed"}),
            json!({"observation":0}),
            json!({"observation":-1,"outcome":"failed"}),
            json!({"observation":0.5,"outcome":"failed"}),
            json!({"observation":"0","outcome":"failed"}),
            json!({"observation":0,"outcome":null}),
            json!({"observation":0,"outcome":"failed","registration":"r"}),
        ] {
            assert!(
                serde_json::from_value::<ConformanceAttemptOutcomeOutput>(wire.clone()).is_err(),
                "{wire}"
            );
        }
    }
}
