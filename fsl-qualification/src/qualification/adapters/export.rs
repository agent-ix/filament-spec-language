// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `language/export` subject: one listed `native-run/2` request carrying
//! an `export` member, executed through the public explicit-export route.

use fsl_command::command::{self, ExportSelection, RequestOverrides, RunLimits};
use fsl_foundation::SettingName;
use ix_trace_rs::implements;
use std::collections::BTreeMap;

use super::{Execution, Failure, Inputs};

#[implements("FR-287-AC-15")]
#[implements("FR-350-AC-45")]
#[implements("FR-350-AC-86")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    operands: &[String],
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    let (file, bytes) =
        super::native_run::request(inputs, fsl_foundation::wire_format::WireFormat::RunRequest)?
            .ok_or_else(|| {
                Failure::decode(
                    "/input/files",
                    "export requires one native-run/2 request with an export member",
                )
            })?;
    let document = fsl_foundation::unique_json::read(bytes)
        .map_err(|message| Failure::decode("/input/files", message))?;
    super::object(&document["request"], "/request")?;
    if document["request"].get("export").is_none() {
        return Err(Failure::decode(
            "/request",
            "export requires an export member",
        ));
    }
    let directory = super::listed_request_directory(inputs, file, bytes, &[])?;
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
    let outcome = match command::run(&fsl_command::command::RunRequest {
        cancel: Some(cancel),
        execution_cancel: Some(cancel),
        export: Some(ExportSelection::Ordinary),
        limits: RunLimits::default(),
        overrides,
        ..fsl_command::command::RunRequest::new(
            &directory.path().join(&file.path),
            &super::native_run::NoAnalysis(std::cell::Cell::new(false)),
        )
    }) {
        Ok(result) => result
            .outcome
            .ok_or_else(|| Failure::decode("", "export route returned no lifecycle outcome"))?,
        Err(error) => error.outcome_document(),
    };
    super::from_document(outcome, None)
}
