// SPDX-License-Identifier: AGPL-3.0-or-later
//! The corpus replay adapter: a corpus `replay-request` file, validated
//! against the published schema, is read by the one FSpec FR-336 replay
//! request reader (`fsl_command::replay_request`, FR-862). Execution remains
//! unsupported until replay joins the evaluator scheduler cohort.

use std::path::Path;

use fsl_replay::{Operation, OutcomeDiagnostic};
use ix_trace_rs::implements;

use super::{document, from_document, Execution, Failure, InputKind, Inputs};

impl From<fsl_command::replay_request::RequestDefect> for Failure {
    fn from(defect: fsl_command::replay_request::RequestDefect) -> Self {
        Failure::decode(defect.pointer(), defect.message())
    }
}

#[implements("FR-350-AC-11", "FSpec-FR-331-AC-87")]
#[implements("FR-350-AC-86")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    _root: &Path,
    _limits: &fsl_replay::CallerLimits,
    _overrides: &[String],
    schema: &jsonschema::JSONSchema,
    _cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    let (_, bytes) = inputs.one(InputKind::ReplayRequest)?;
    drop(document(bytes, schema)?);
    fsl_command::replay_request::validate(bytes)
        .map_err(|defect| Failure::decode(defect.pointer(), defect.message()))?;
    let diagnostic = OutcomeDiagnostic::new(
        Some("unsupported-requested-capability"),
        "unknown_required_feature",
        None,
        "the replay route does not yet supply the accounting scheduler cohort",
    );
    let document = fsl_replay::OutcomeDocument::new(
        Operation::Replay,
        None,
        filament_semantic_value::catalog::Category::Unsupported,
    )
    .with_diagnostics(vec![diagnostic]);
    from_document(document, None)
}

#[cfg(test)]
mod depth_tests {
    use ix_trace_rs::trace;

    #[trace("TC-1325", "FR-350-AC-11")]
    #[test]
    fn malformed_typed_witnesses_at_depth_keep_the_decode_partition() {
        let mut schema: serde_json::Value = serde_json::from_slice(
            filament_specification::published_file("proposals/conformance-corpus-v1/schema.json")
                .expect("pinned FSpec publishes the corpus schema"),
        )
        .expect("the selected schema is JSON");
        let alternatives = schema["$defs"]["WitnessValue"]["oneOf"]
            .as_array()
            .expect("the published discriminated alternatives")
            .len();
        assert_eq!(
            super::super::guard_witness_alternatives(&mut schema),
            alternatives
        );
        let schema = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .with_document("urn:filament:conformance-corpus:v1".to_owned(), schema)
            .compile(
                &serde_json::json!({"$ref":"urn:filament:conformance-corpus:v1#/$defs/WitnessValue"}),
            )
            .expect("the actual published witness schema compiles");
        let mut valid = br#"{"kind":"sequence","elements":["#.repeat(192);
        valid.extend_from_slice(br#"{"kind":"boolean","value":true}"#);
        valid.extend_from_slice(&b"]}".repeat(192));
        let admitted = super::super::document(&valid, &schema)
            .unwrap_or_else(|_| panic!("a schema-valid deep witness remains admitted"));
        drop(admitted);
        let mut bytes = br#"{"kind":"sequence","elements":["#.repeat(192);
        bytes.extend_from_slice(br#"{"kind":"boolean","value":"not-a-boolean"}"#);
        bytes.extend_from_slice(&b"]}".repeat(192));
        let failure = match super::super::document(&bytes, &schema) {
            Ok(value) => {
                drop(value);
                panic!("a mistyped witness leaf must refuse after deep JSON admission");
            }
            Err(failure) => failure,
        };
        assert_eq!(failure.cause, Some("corpus-decode"));
        assert!(!failure.message.contains("recursion limit"));
    }
}
