// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-350: source-backed specialized requests through the selected Driver host.

use std::collections::BTreeMap;

use filament_semantic_value::catalog::Category;
use fsl_command::command::{RequestOverrides, RunLimits};
use fsl_foundation::SettingName;
use ix_trace_rs::implements;
use serde::Deserialize;

use super::{Execution, Failure, InputFile, Inputs};

pub(super) use crate::specialized_run_input::selects;

#[implements("FR-567-AC-14", "FR-350-AC-36")]
#[implements("FR-350-AC-78")]
pub(in crate::qualification) fn requires_host(
    vector: &super::Vector,
    root: &std::path::Path,
) -> bool {
    if super::native_monitor::requires_host(vector, root) {
        return true;
    }
    // Host selection must survive an unreadable listed dependency. Inspect only
    // confined listed request envelopes, as the monitor preflight does.
    if vector.input.files.iter().any(|file| {
        if file.kind != super::InputKind::Input {
            return false;
        }
        let Ok(relative) = super::safe_input_path(&file.path, "/input/files") else {
            return false;
        };
        let Ok(path) = std::fs::canonicalize(root.join(relative)) else {
            return false;
        };
        path.starts_with(root)
            && std::fs::read(path)
                .ok()
                .and_then(|bytes| fsl_foundation::unique_json::read(&bytes).ok())
                .is_some_and(|document| crate::lowering_run_input::selects(&document))
    }) {
        return true;
    }
    Inputs::read(vector, root).is_ok_and(|inputs| {
        super::native_run::request(&inputs, fsl_foundation::wire_format::WireFormat::RunRequest)
            .is_ok_and(|request| {
                request.is_some_and(|(_, bytes)| {
                    fsl_foundation::unique_json::read(bytes).is_ok_and(|document| {
                        selects(&document) || crate::lowering_run_input::selects(&document)
                    })
                })
            })
    })
}

#[implements("FR-287-AC-15")]
#[implements(
    "FR-350-AC-37",
    "FR-350-AC-38",
    "FR-350-AC-39",
    "FR-350-AC-40",
    "FR-350-AC-41",
    "FR-567-AC-13"
)]
#[ix_trace_rs::string_edge]
#[implements("FR-350-AC-77", "FR-350-AC-78", "FR-350-AC-79", "FR-350-AC-80")]
#[implements("FR-350-AC-86")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    operands: &[String],
    host: Option<&dyn crate::qualify::NativeAnalysis>,
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    let document = fsl_foundation::unique_json::read(bytes)
        .map_err(|message| Failure::decode("/input/files", message))?;
    let lowering = crate::lowering_run_input::selects(&document);
    if !(if lowering {
        crate::lowering_run_input::admits_subset(&document)
    } else {
        crate::specialized_run_input::admits_subset(&document)
    }) {
        return Err(Failure::decode("/request", "qualification requires one exclusive source-backed lowering, testing, executing-plan or synthesis selection"));
    }
    let references = if lowering {
        crate::lowering_run_input::references(&document)
    } else {
        crate::specialized_run_input::references(&document)
    };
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
    let host = host.ok_or_else(|| Failure::decode("", "specialized host was not preflighted"))?;
    let result = host.run_specialized(
        &directory.path().join(&file.path),
        RunLimits::default(),
        &overrides,
        cancel,
    );
    let (bytes, category, additional_native_value) = match result {
        Ok(result) => {
            let plan_family =
                if document["request"].get("synthesis").is_some() && result.outcome.is_none() {
                    matches!(
                        synthesis_family(result.value.as_value())?,
                        SynthesisFamily::Plan
                    )
                } else {
                    false
                };
            let category = Category::ALL
                .into_iter()
                .find(|category| category.exit_code() == result.exit_code)
                .ok_or_else(|| {
                    Failure::decode("", "native run returned an unknown exit category")
                })?;
            let native_value = result.outcome.is_none();
            let bytes = match result.outcome {
                Some(outcome) => fsl_command::outcome_format::outcome_document_bytes(&outcome)
                    .map_err(|error| Failure::decode("", error.to_string()))?,
                None => result
                    .value
                    .to_bytes()
                    .map_err(|error| Failure::decode("", error.to_string()))?,
            };
            if lowering && native_value {
                fsl_analyze::tl_lowering_result::read_tl_lowering_result(
                    &bytes,
                    fsl_replay::spine::NativeRunLimits::UNBOUNDED,
                )
                .map_err(|error| Failure::decode("", error.to_string()))?;
            }
            (bytes, category, native_value && (lowering || plan_family))
        }
        Err(error) => {
            let outcome = error.outcome_document();
            let category = outcome.category();
            let bytes = fsl_command::outcome_format::outcome_document_bytes(&outcome)
                .map_err(|error| Failure::decode("", error.to_string()))?;
            (bytes, category, false)
        }
    };
    let actual = fsl_foundation::unique_json::read(&bytes)
        .map_err(|message| Failure::decode("", message))?;
    Ok(Execution {
        actual,
        bytes: Some(bytes),
        // A typed lowering/plan semantic status is part of its complete value.
        // An oracle mismatch remains a mismatch even when that status is not success.
        partition: if additional_native_value && category != Category::InternalFailure {
            super::Partition::Result
        } else {
            super::partition(category)
        },
    })
}

#[derive(Deserialize)]
enum SynthesisFamily {
    #[serde(rename = "filament.synthesis-outcome/v1")]
    Value,
    #[serde(rename = "filament.plan-outcome/v1")]
    Plan,
}

#[implements("FR-350-AC-80")]
#[ix_trace_rs::string_edge]
fn synthesis_family(document: &serde_json::Value) -> Result<SynthesisFamily, Failure> {
    let format = document
        .pointer("/synthesis/format")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| Failure::decode("/synthesis/format", "requires a format string"))?;
    serde_json::from_value(serde_json::Value::String(format.to_owned()))
        .map_err(|error| Failure::decode("/synthesis/format", error.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FR-350-AC-80")]
    fn synthesis_family_is_selected_only_by_its_typed_format() {
        for (format, plan) in [
            ("filament.plan-outcome/v1", true),
            ("filament.synthesis-outcome/v1", false),
        ] {
            let document = json!({"synthesis":{"format":format,"plan":"arbitrary user-looking member","candidate":7}});
            assert_eq!(
                matches!(synthesis_family(&document).unwrap(), SynthesisFamily::Plan),
                plan
            );
        }
        for document in [
            json!({"synthesis":{"plan":{},"status":"optimal"}}),
            json!({"synthesis":{"format":null}}),
            json!({"synthesis":{"format":123}}),
            json!({"synthesis":{"format":{"filament.plan-outcome/v1":null}}}),
            json!({"synthesis":{"format":{"filament.synthesis-outcome/v1":null}}}),
            json!({"synthesis":{"format":"filament.plan-outcome/v2"}}),
        ] {
            let failure = synthesis_family(&document).err().unwrap();
            assert_eq!(failure.pointer, "/synthesis/format");
            assert_eq!(failure.cause, Some("corpus-decode"));
        }
    }
}
