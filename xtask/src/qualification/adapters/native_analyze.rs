// SPDX-License-Identifier: AGPL-3.0-or-later
//! Listed source-backed native analysis and its complete typed outcome.

use fsl_command::command::{self, CommandLimits, RunLimits};
use ix_trace_rs::implements;

use super::{Execution, Failure, InputFile, Inputs};

mod negotiation;
use negotiation::NativeNegotiation;

#[implements("FR-350-AC-27")]
#[ix_trace_rs::string_edge]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    operands: &[String],
) -> Result<Execution, Failure> {
    let document = fsl_command::unique_json::read(bytes)
        .map_err(|message| Failure::decode("/input/files", message))?;
    let request = super::object(&document["request"], "/request")?;
    if request.contains_key("package") || !request.contains_key("program") {
        return Err(Failure::decode(
            "/request",
            "native analysis requires a source-backed program",
        ));
    }
    let directory = super::listed_request_directory(inputs, file, bytes, &[])?;
    let parsed = fsl_foundation::setting::parse_operands(operands.iter().map(String::as_str))
        .map_err(|error| Failure::decode("/limits", error.to_string()))?;
    let mut limits = CommandLimits::analyze();
    for (setting, bound) in parsed {
        // As with other subjects, a setting for a stage this operation does
        // not run does not select that stage.
        if matches!(setting, fsl_foundation::SettingName::Stage(stage) if !limits.exposes(stage)) {
            continue;
        }
        limits
            .set(setting, bound)
            .map_err(|error| Failure::decode("/limits", error.to_string()))?;
    }
    let cancel = fsl_replay::Cancel::new();
    let reference = fsl_analyze::analyze::Engine::hybrid_reference().map_err(|error| Failure {
        code: "qualification_fault",
        cause: Some("native-engine-registration"),
        pointer: String::new(),
        message: format!("{error:?}"),
    })?;
    let engines =
        fsl_analyze::analyze::Engines::fsl_with_reference_hybrid().map_err(|error| Failure {
            code: "qualification_fault",
            cause: Some("native-engine-registration"),
            pointer: String::new(),
            message: format!("{error:?}"),
        })?;
    let negotiation = NativeNegotiation::new(&engines);
    let result = command::analyze_with_providers_and_limits(
        &directory.path().join(&file.path),
        RunLimits::default(),
        &limits,
        &negotiation,
        vec![reference],
        &fsl_analyze::provider::ProviderOptions::default(),
        &cancel,
    );
    let bytes = match result {
        Ok(result) => result
            .value
            .to_bytes()
            .map_err(|error| Failure::decode("", error.to_string())),
        Err(error) => error
            .outcome_document(fsl_replay::Operation::Analyze)
            .to_bytes()
            .map_err(|error| Failure::decode("", error.to_string())),
    }?;
    let actual =
        fsl_command::unique_json::read(&bytes).map_err(|message| Failure::decode("", message))?;
    let category_name = actual.get("category").and_then(serde_json::Value::as_str);
    let category = filament_semantic_value::catalog::Category::ALL
        .into_iter()
        .find(|category| Some(category.as_str()) == category_name)
        .ok_or_else(|| Failure::decode("", "analyze returned an unknown category"))?;
    let partition = super::partition(category);
    Ok(Execution {
        actual,
        bytes: Some(bytes),
        partition,
    })
}
