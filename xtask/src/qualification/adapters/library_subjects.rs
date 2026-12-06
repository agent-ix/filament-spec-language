// SPDX-License-Identifier: AGPL-3.0-or-later
//! Library-level corpus subjects beyond the formatter, compiler and runtime
//! (QSL-4219). `CLAIMED` is the one table of pairs this module executes;
//! `is_fsl_subject` and the dispatch read it. A new pair adds a row to
//! `CLAIMED` and one arm to `execute`.

use ix_trace_rs::implements;
use serde_json::json;

use super::{Execution, Failure, Inputs, Partition};
use crate::qualification::{ConsumerType, Operation};

/// Pairs this module executes.
pub(in crate::qualification) const CLAIMED: &[(ConsumerType, &str)] = &[
    (ConsumerType::Tool, "analyze"),
    (ConsumerType::Tool, "prove"),
    (ConsumerType::Language, "export"),
    (ConsumerType::Tool, "read-result"),
    (ConsumerType::Tool, "refinement-gate"),
    (ConsumerType::Tool, "qualify-corpus"),
    (ConsumerType::Tool, "attach-evidence"),
    (ConsumerType::Tool, "lineage"),
    (ConsumerType::Tool, "view"),
    (ConsumerType::Tool, "protocol-analysis"),
    (ConsumerType::Tool, "recording-analysis"),
    (ConsumerType::Tool, "parse-cst"),
    (ConsumerType::Tool, "linked-protocol"),
    (ConsumerType::Tool, "protocol-refinement"),
    (ConsumerType::Tool, "composition-analysis"),
    (ConsumerType::Tool, "planner-settlement"),
];

/// Whether `(consumer, operation)` is executed by this module.
#[implements("FR-350-AC-43")]
pub(super) fn claims(consumer: ConsumerType, operation: &Operation) -> bool {
    CLAIMED
        .iter()
        .any(|(kind, name)| *kind == consumer && *name == operation.as_str())
}

/// Execute one claimed pair, or `None` when this module does not own it.
#[implements(
    "FR-350-AC-43",
    "FR-350-AC-44",
    "FR-350-AC-45",
    "FR-350-AC-63",
    "FR-350-AC-64",
    "FR-350-AC-66",
    "FR-350-AC-67",
    "FR-350-AC-68",
    "FR-350-AC-73"
)]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    consumer: ConsumerType,
    operation: &Operation,
    overrides: &[String],
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
    schemas: &super::Schemas,
    limits: &fsl_replay::CallerLimits,
) -> Option<Result<Execution, Failure>> {
    if !claims(consumer, operation) {
        return None;
    }
    Some(match (consumer, operation.as_str()) {
        (ConsumerType::Tool, "analyze") => analyze(inputs, overrides, analysis),
        (ConsumerType::Tool, "prove") => prove(inputs, overrides),
        (ConsumerType::Language, "export") => super::export::execute(inputs, overrides),
        (ConsumerType::Tool, "read-result") => super::read_result::execute(inputs),
        (ConsumerType::Tool, "refinement-gate") => super::refinement_gate::request(inputs)
            .and_then(|(file, bytes)| super::refinement_gate::execute(inputs, file, bytes)),
        (ConsumerType::Tool, "qualify-corpus") => super::qualify_corpus::request(inputs)
            .and_then(|(file, bytes)| super::qualify_corpus::execute(inputs, file, bytes, schemas)),
        (ConsumerType::Tool, "attach-evidence") => {
            super::decided_contracts::attach_evidence(inputs)
        }
        (ConsumerType::Tool, "lineage") => super::decided_contracts::counterexample_lineage(inputs),
        (ConsumerType::Tool, "view") => super::decided_contracts::view(inputs),
        (ConsumerType::Tool, "protocol-analysis") => {
            super::protocol_analysis::execute(inputs, overrides, analysis)
        }
        (ConsumerType::Tool, "recording-analysis") => {
            super::recording_analysis::execute(inputs, overrides, analysis)
        }
        (ConsumerType::Tool, "parse-cst") => super::parse_cst::execute(inputs, limits.spine.source),
        (ConsumerType::Tool, "linked-protocol") => {
            super::linked_protocol::execute(inputs, overrides, limits)
        }
        (ConsumerType::Tool, "protocol-refinement") => {
            super::protocol_refinement::execute(inputs, overrides, analysis)
        }
        (ConsumerType::Tool, "composition-analysis") => {
            super::composition_analysis::execute(inputs, overrides, analysis)
        }
        (ConsumerType::Tool, "planner-settlement") => {
            super::planner_settlement::execute(inputs, overrides, analysis)
        }
        _ => return None,
    })
}

/// `tool/analyze`: the native analyze route of AC-27, reached by a tool consumer.
#[implements("FR-350-AC-27", "FR-350-AC-43")]
fn analyze(
    inputs: &Inputs<'_>,
    operands: &[String],
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
) -> Result<Execution, Failure> {
    let (file, bytes) = super::native_run::request(
        inputs,
        fsl_foundation::wire_format::WireFormat::AnalyzeRequest,
    )?
    .ok_or_else(|| {
        Failure::decode(
            "/input/files",
            "analyze requires one native-analyze/1 request",
        )
    })?;
    super::native_analyze::execute(inputs, file, bytes, operands, analysis)
}

/// Execute `fsl prove` through the library route the driver calls
/// (`fsl_command::command::prove_with_limits`). The request is exactly one
/// listed `native-prove/1` input (staged with the duplicate-path and
/// unlisted-reference checks of the other native adapters), or, when the
/// vector lists none, exactly one `source` file given to the route as the
/// request operand, as `fsl prove <file>` would. The actual value is the
/// settled outcome's first diagnostic, else its result, with the category's
/// exit code under `exit_code`. It is compared as a value
/// (`Partition::Result`), so a differing expected member settles the vector
/// `failed`, never `unsupported`. A route that negotiates claim items is
/// rejected, as in `native_run`: no disposition is simulated.
#[implements("FR-350-AC-44")]
fn prove(inputs: &Inputs<'_>, operands: &[String]) -> Result<Execution, Failure> {
    use fsl_command::command::{prove_with_limits, CommandLimits, RunLimits};
    let (directory, request_path) = match super::native_run::request(
        inputs,
        fsl_foundation::wire_format::WireFormat::ProveRequest,
    )? {
        Some((file, bytes)) => (
            super::listed_request_directory(inputs, file, bytes, &[])?,
            file.path.clone(),
        ),
        None => {
            let (source, _) = inputs.one(super::InputKind::Source)?;
            let directory = tempfile::tempdir()
                .map_err(|error| Failure::io("temporary directory", error.to_string()))?;
            let mut seen = std::collections::BTreeSet::new();
            for (listed, content) in &inputs.files {
                let relative = super::safe_input_path(&listed.path, "/input/files")?;
                if !seen.insert(relative.clone()) {
                    return Err(Failure::decode(
                        "/input/files",
                        "duplicate listed input path",
                    ));
                }
                let path = directory.path().join(relative);
                if let Some(parent) = path.parent() {
                    std::fs::create_dir_all(parent)
                        .map_err(|error| Failure::io(&listed.path, error.to_string()))?;
                }
                std::fs::write(path, content)
                    .map_err(|error| Failure::io(&listed.path, error.to_string()))?;
            }
            (directory, source.path.clone())
        }
    };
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
        &directory.path().join(&request_path),
        RunLimits::default(),
        &limits,
        &negotiation,
        &cancel,
    );
    if negotiation.0.get() {
        return Err(Failure::decode(
            "/request",
            "prove negotiation is outside the qualification request subset",
        ));
    }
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

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-350-AC-43")]
    fn claimed_pairs_are_unique_and_have_dispatch_arms() {
        let inputs = Inputs {
            files: Vec::new(),
            unreadable_bytes: Vec::new(),
        };
        let schemas = super::super::Schemas::new(
            &crate::published_fspec::directory("proposals/").path(),
            &serde_json::from_slice(
                filament_specification::published_file(
                    "proposals/conformance-corpus-v1/fixtures/complete-v1.json",
                )
                .expect("published corpus"),
            )
            .expect("corpus JSON"),
        )
        .expect("schemas");
        let mut seen = std::collections::BTreeSet::new();
        for &(consumer, operation) in CLAIMED {
            assert!(
                seen.insert((format!("{consumer:?}"), operation)),
                "duplicate {consumer:?}/{operation}"
            );
            let operation =
                serde_json::from_value(serde_json::json!(operation)).expect("operation");
            assert!(
                execute(
                    &inputs,
                    consumer,
                    &operation,
                    &[],
                    None,
                    &schemas,
                    &fsl_replay::CallerLimits::default()
                )
                .is_some(),
                "claimed pair has an arm"
            );
        }
    }
}
