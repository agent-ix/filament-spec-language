// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compilation of the published outcome schema.

use super::OUTCOME_SCHEMA_1;

/// Why the embedded published outcome schema does not compile.
#[derive(Debug, thiserror::Error)]
#[doc(hidden)]
pub enum OutcomeSchemaError {
    #[error(transparent)]
    Parse(#[from] serde_json::Error),
    #[error("{reason}")]
    Compile { reason: String },
}

/// The published outcome schema, compiled for one read: the reader keeps no
/// process-wide cache (FR-284-AC-4).
#[doc(hidden)]
pub fn outcome_schema() -> Result<jsonschema::JSONSchema, OutcomeSchemaError> {
    let schema: serde_json::Value = serde_json::from_str(OUTCOME_SCHEMA_1)?;
    jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .map_err(|error| OutcomeSchemaError::Compile {
            reason: error.to_string(),
        })
}
