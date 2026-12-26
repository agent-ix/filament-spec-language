// SPDX-License-Identifier: AGPL-3.0-or-later
//! A model unit whose record names a field with a reserved word is refused
//! naming the model file, the line and column, and the word.

use fsl_command::command::{self, CheckInputs};
use ix_trace_rs::trace;
use serde_json::Value;
use std::path::PathBuf;

const MODEL: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"t/a\";\n\
    record Limit { n: Integer;\n\
      value: Integer;\n\
    }\n\
    population limits: Limit;\n";

const RULES: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile P = \"filament.model.complete/v1\";\n\
    model M = \"t/a\";\n\
    invariant Pos using P on M::Limit at current {\n\
      self.value >= 0\n\
    }\n";

fn refusal_message(model: &str) -> String {
    let directory = tempfile::tempdir().unwrap();
    let rules = directory.path().join("a-rules.fsl");
    let model_path = directory.path().join("a-model.fsl");
    std::fs::write(&rules, RULES).unwrap();
    std::fs::write(&model_path, model).unwrap();
    let inputs = CheckInputs {
        models: vec![("t/a".to_owned(), PathBuf::from(&model_path))],
        ..CheckInputs::default()
    };
    let outcome = command::check_outcome(&rules, &inputs);
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(outcome.document()).unwrap(),
    )
    .unwrap();
    assert_eq!(document["category"], "refusal", "{document}");
    document["diagnostics"][0]["message"]
        .as_str()
        .unwrap_or_default()
        .to_owned()
}

/// The refusal for a reserved-word field names the model file, the line and
/// column of the word, and says the word is reserved.
#[test]
#[trace("FR-866-AC-12")]
fn a_reserved_word_field_is_refused_with_file_line_column_and_word() {
    let message = refusal_message(MODEL);
    assert!(message.contains("a-model.fsl:4:1"), "{message}");
    assert!(
        message.contains("`value` is a reserved word and cannot be used as a field name"),
        "{message}"
    );
}
