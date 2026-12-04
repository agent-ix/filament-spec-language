// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-350: source-backed specialized requests through the selected Driver host.

use std::collections::BTreeMap;

use filament_semantic_value::catalog::Category;
use fsl_command::command::{RequestOverrides, RunLimits};
use fsl_foundation::SettingName;
use ix_trace_rs::implements;

use super::{Execution, Failure, InputFile, Inputs};

pub(super) use fsl_conformance::specialized_run_input::selects;

#[implements("FR-567-AC-14")]
pub(in crate::qualification) fn requires_host(
    vector: &super::Vector,
    root: &std::path::Path,
) -> bool {
    Inputs::read(vector, root).is_ok_and(|inputs| {
        super::native_run::request(&inputs, fsl_foundation::wire_format::WireFormat::RunRequest)
            .is_ok_and(|request| {
                request.is_some_and(|(_, bytes)| {
                    fsl_command::unique_json::read(bytes).is_ok_and(|document| selects(&document))
                })
            })
    })
}

#[implements(
    "FR-350-AC-37",
    "FR-350-AC-38",
    "FR-350-AC-39",
    "FR-350-AC-40",
    "FR-350-AC-41",
    "FR-567-AC-13"
)]
#[ix_trace_rs::string_edge]
#[implements("FR-350-AC-30", "FR-350-AC-31")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    operands: &[String],
    host: Option<&dyn crate::qualify::NativeAnalysis>,
) -> Result<Execution, Failure> {
    let document = fsl_command::unique_json::read(bytes)
        .map_err(|message| Failure::decode("/input/files", message))?;
    if !fsl_conformance::specialized_run_input::admits_subset(&document) {
        return Err(Failure::decode("/request", "specialized qualification requires one source-backed testing, executing-plan or value-synthesis selection"));
    }
    let references = fsl_conformance::specialized_run_input::references(&document);
    let directory = super::listed_request_directory(inputs, file, bytes, &references)?;
    let parsed = fsl_foundation::setting::parse_operands(operands.iter().map(String::as_str))
        .map_err(|error| Failure::decode("/limits", error.to_string()))?;
    let mut stages = BTreeMap::new();
    let mut accounting = BTreeMap::new();
    for (setting, bound) in parsed {
        match setting {
            SettingName::Stage(setting) => {
                stages.insert(setting, bound);
            }
            SettingName::Accounting(setting) => {
                accounting.insert(setting, bound);
            }
        }
    }
    let overrides = RequestOverrides {
        limits: (!stages.is_empty()).then_some(&stages),
        accounting: (!accounting.is_empty()).then_some(&accounting),
        ..RequestOverrides::default()
    };
    let cancel = fsl_replay::Cancel::new();
    let host = host.ok_or_else(|| Failure::decode("", "specialized host was not preflighted"))?;
    let result = host.run_specialized(
        &directory.path().join(&file.path),
        RunLimits::default(),
        &overrides,
        &cancel,
    );
    let (bytes, category, lifecycle) = match result {
        Ok(result) => {
            if document["request"].get("synthesis").is_some()
                && result
                    .value
                    .as_value()
                    .pointer("/synthesis/format")
                    .and_then(serde_json::Value::as_str)
                    != Some("filament.synthesis-outcome/v1")
            {
                return Err(Failure::decode("/request/synthesis", "qualification selects value synthesis; another synthesis result is outside this fixture mode"));
            }
            let category = Category::ALL
                .into_iter()
                .find(|category| category.exit_code() == result.exit_code)
                .ok_or_else(|| {
                    Failure::decode("", "native run returned an unknown exit category")
                })?;
            let lifecycle = result.outcome.is_some();
            let bytes = match result.outcome {
                Some(outcome) => outcome
                    .to_bytes()
                    .map_err(|error| Failure::decode("", error.to_string()))?,
                None => result
                    .value
                    .to_bytes()
                    .map_err(|error| Failure::decode("", error.to_string()))?,
            };
            (bytes, category, lifecycle)
        }
        Err(error) => {
            let outcome = error.outcome_document(fsl_replay::Operation::Execute);
            let category = outcome.category();
            let bytes = outcome
                .to_bytes()
                .map_err(|error| Failure::decode("", error.to_string()))?;
            (bytes, category, true)
        }
    };
    let actual =
        fsl_command::unique_json::read(&bytes).map_err(|message| Failure::decode("", message))?;
    let native = lifecycle.then(|| crate::qualify::assess_native_outcome(&actual));
    Ok(Execution {
        actual,
        bytes: Some(bytes),
        partition: super::partition(category),
        category: Some(category),
        native,
    })
}
