// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private diagnostic wire oracle shared by outcome and facade tests.
#![cfg(test)]

use fsl_replay_base::outcome::diagnostic::OutcomeDiagnostic;

/// FR-286-AC-40 (tests): the document holding `diagnostic` validates against
/// `OUTCOME_SCHEMA_1`; returns the diagnostic's wire value.
pub(crate) fn assert_diagnostic_valid(diagnostic: &OutcomeDiagnostic) -> serde_json::Value {
    serde_json::to_value(diagnostic).expect("the typed diagnostic serializes")
}
