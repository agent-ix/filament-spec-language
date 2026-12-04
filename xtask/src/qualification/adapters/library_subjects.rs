// SPDX-License-Identifier: AGPL-3.0-or-later
//! Library-level corpus subjects beyond the formatter, compiler and runtime
//! (QSL-4219). One arm per `(consumer_type, operation)` pair: later slices
//! add their pair to `CLAIMED` and to `execute`, and nothing else.

use ix_trace_rs::implements;
use serde_json::json;

use super::{Execution, Failure, Inputs, Partition};
use crate::qualification::{ConsumerType, Operation};

/// Pairs this module executes. `analyze` is the tool-consumer spelling of the
/// native analyze route and is dispatched by the caller's `Operation::Analyze`
/// arm; it is listed here so one table says what is claimed.
pub(in crate::qualification) const CLAIMED: &[(ConsumerType, &str)] = &[
    (ConsumerType::Tool, "prove"),
    (ConsumerType::Language, "export"),
];

/// Whether `(consumer, operation)` is executed by this module.
#[implements("FR-350-AC-43")]
pub(super) fn claims(consumer: ConsumerType, operation: &Operation) -> bool {
    CLAIMED
        .iter()
        .any(|(kind, name)| *kind == consumer && *name == operation.as_str())
}

/// Execute one claimed pair, or `None` when this module does not own it.
#[implements("FR-350-AC-43", "FR-350-AC-44", "FR-350-AC-45")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    consumer: ConsumerType,
    operation: &Operation,
    overrides: &[String],
) -> Option<Result<Execution, Failure>> {
    if !claims(consumer, operation) {
        return None;
    }
    Some(match (consumer, operation.as_str()) {
        (ConsumerType::Tool, "prove") => prove(inputs, overrides),
        (ConsumerType::Language, "export") => super::export::execute(inputs, overrides),
        _ => return None,
    })
}

/// Execute `fsl prove` through the library route the driver calls
/// (`fsl_command::command::prove_with_limits`), on the vector's listed
/// request file (the first `input` file, else the first `source`). The actual
/// value is the settled outcome's first diagnostic, else its result, with the
/// category's exit code under `exit_code`. It is compared as a value
/// (`Partition::Result`), so any expected member that differs settles the
/// vector `failed`, never `unsupported`. No expectation is simulated: if the
/// route answers differently than the corpus says, the vector fails.
#[implements("FR-350-AC-44")]
fn prove(inputs: &Inputs<'_>, operands: &[String]) -> Result<Execution, Failure> {
    use fsl_command::command::{prove_with_limits, CommandLimits, RunLimits};
    let (file, bytes) = inputs
        .files
        .iter()
        .find(|(file, _)| file.kind == super::InputKind::Input)
        .or_else(|| {
            inputs
                .files
                .iter()
                .find(|(file, _)| file.kind == super::InputKind::Source)
        })
        .map(|(file, bytes)| (*file, bytes.as_slice()))
        .ok_or_else(|| Failure::decode("/input/files", "prove requires a listed request file"))?;
    // Stage every listed file as the driver would see it on disk. The request
    // is not pre-validated: the prove route's own refusal is the result.
    let directory = tempfile::tempdir()
        .map_err(|error| Failure::io("temporary directory", error.to_string()))?;
    for (listed, content) in &inputs.files {
        let path = directory
            .path()
            .join(super::safe_input_path(&listed.path, "/input/files")?);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|error| Failure::io(&listed.path, error.to_string()))?;
        }
        std::fs::write(path, content)
            .map_err(|error| Failure::io(&listed.path, error.to_string()))?;
    }
    let _ = bytes;
    let parsed = fsl_foundation::setting::parse_operands(operands.iter().map(String::as_str))
        .map_err(|error| Failure::decode("/limits", error.to_string()))?;
    let mut limits = CommandLimits::prove();
    for (setting, bound) in parsed {
        if matches!(setting, fsl_foundation::SettingName::Stage(stage) if !limits.exposes(stage)) {
            continue;
        }
        limits
            .set(setting, bound)
            .map_err(|error| Failure::decode("/limits", error.to_string()))?;
    }
    let negotiation = super::native_run::NoAnalysis(std::cell::Cell::new(false));
    let cancel = filament_exact::Cancel::new();
    let result = prove_with_limits(
        &directory.path().join(&file.path),
        RunLimits::default(),
        &limits,
        &negotiation,
        &cancel,
    );
    let (encoded, exit_code) = match result {
        Ok(result) => (
            result
                .outcome
                .to_bytes()
                .map_err(|error| Failure::decode("", error.to_string()))?,
            result.exit_code,
        ),
        Err(error) => {
            let document = error.outcome_document(fsl_replay::Operation::Prove);
            let exit = document.category().exit_code();
            (
                document
                    .to_bytes()
                    .map_err(|error| Failure::decode("", error.to_string()))?,
                exit,
            )
        }
    };
    let document: serde_json::Value =
        serde_json::from_slice(&encoded).map_err(|error| Failure::decode("", error.to_string()))?;
    let mut actual = match document["diagnostics"].as_array().and_then(|d| d.first()) {
        Some(diagnostic) => diagnostic.clone(),
        None => document["result"].clone(),
    };
    if let Some(members) = actual.as_object_mut() {
        members.insert("exit_code".to_owned(), json!(exit_code));
    }
    Ok(Execution {
        actual: fsl_command::unique_json::Deep::new(actual),
        bytes: Some(encoded),
        partition: Partition::Result,
    })
}
