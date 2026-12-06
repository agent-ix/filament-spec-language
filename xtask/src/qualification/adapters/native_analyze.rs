// SPDX-License-Identifier: AGPL-3.0-or-later
//! Listed source-backed native analysis and its complete typed outcome.

use fsl_command::command::{CommandLimits, RunLimits};
use ix_trace_rs::implements;

use super::{Execution, Failure, InputFile, Inputs};

#[implements("FR-350-AC-27", "FR-567-AC-12")]
#[ix_trace_rs::string_edge]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    operands: &[String],
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
) -> Result<Execution, Failure> {
    execute_selected(inputs, file, bytes, operands, analysis, false)
}

/// Recording qualification also accepts the original listed package handoff.
#[implements("FR-350-AC-73")]
pub(super) fn execute_recording(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    operands: &[String],
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
) -> Result<Execution, Failure> {
    execute_selected(inputs, file, bytes, operands, analysis, true)
}

#[implements("FR-350-AC-27", "FR-350-AC-73", "FR-567-AC-12")]
#[ix_trace_rs::string_edge]
fn execute_selected(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    operands: &[String],
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
    package_allowed: bool,
) -> Result<Execution, Failure> {
    let document = fsl_command::unique_json::read(bytes)
        .map_err(|message| Failure::decode("/input/files", message))?;
    let request = super::object(&document["request"], "/request")?;
    let source = request.contains_key("program");
    let package = request.contains_key("package");
    if source == package || (package && !package_allowed) {
        return Err(Failure::decode(
            "/request",
            if package_allowed {
                "recording analysis requires one source program or package handoff"
            } else {
                "native analysis requires a source-backed program"
            },
        ));
    }
    if package_allowed
        && !request
            .get("items")
            .and_then(serde_json::Value::as_array)
            .is_some_and(|items| items.iter().any(|item| item.get("recording").is_some()))
    {
        return Err(Failure::decode(
            "/request/items",
            "recording analysis requires a selected recording",
        ));
    }
    let directory = super::listed_request_directory(inputs, file, bytes, &[])?;
    let limits = command_limits(operands)?;
    let cancel = fsl_replay::Cancel::new();
    let analysis =
        analysis.ok_or_else(|| Failure::decode("", "analysis host was not preflighted"))?;
    let result = analysis.analyze(
        &directory.path().join(&file.path),
        RunLimits::default(),
        &limits,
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

#[implements("FR-350-AC-70")]
pub(super) fn command_limits(operands: &[String]) -> Result<CommandLimits, Failure> {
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
    Ok(limits)
}
