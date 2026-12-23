// SPDX-License-Identifier: AGPL-3.0-or-later
//! Listed native analysis inputs and their complete typed outcome.

use fsl_command::command::{CommandLimits, RunLimits};
use ix_trace_rs::implements;

use super::{Execution, Failure, InputFile, Inputs};

#[implements("FR-350-AC-27", "FR-567-AC-12")]
#[implements("FR-350-AC-86")]
#[ix_trace_rs::string_edge]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    operands: &[String],
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    execute_selected(inputs, file, bytes, operands, analysis, cancel, false)
}

/// Recording qualification also accepts the original listed package handoff.
#[implements("FR-350-AC-73")]
#[implements("FR-350-AC-86")]
pub(super) fn execute_recording(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    operands: &[String],
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    execute_selected(inputs, file, bytes, operands, analysis, cancel, true)
}

#[implements("FR-287-AC-15")]
#[implements("FR-350-AC-27", "FR-350-AC-73", "FR-567-AC-12")]
#[implements("FR-350-AC-86")]
#[ix_trace_rs::string_edge]
fn execute_selected(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    operands: &[String],
    analysis: Option<&dyn crate::qualify::NativeAnalysis>,
    cancel: &fsl_replay::Cancel,
    package_allowed: bool,
) -> Result<Execution, Failure> {
    let document = fsl_foundation::unique_json::read(bytes)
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
    let analysis =
        analysis.ok_or_else(|| Failure::decode("", "analysis host was not preflighted"))?;
    let result = analysis.analyze(
        &directory.path().join(&file.path),
        RunLimits::default(),
        &limits,
        cancel,
    );
    let bytes = match result {
        Ok(result) => result
            .value
            .to_bytes()
            .map_err(|error| Failure::decode("", error.to_string())),
        Err(error) => {
            fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                .map_err(|error| Failure::decode("", error.to_string()))
        }
    }?;
    let actual = fsl_foundation::unique_json::read(&bytes)
        .map_err(|message| Failure::decode("", message))?;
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
        if !limits.exposes(setting) {
            continue;
        }
        limits
            .set(setting, bound)
            .map_err(|error| Failure::decode("/limits", error.to_string()))?;
    }
    Ok(limits)
}

#[cfg(test)]
mod tests {
    use std::{cell::Cell, path::Path};

    use ix_trace_rs::trace;
    use serde_json::json;

    use super::*;

    #[derive(Default)]
    struct Host {
        calls: Cell<usize>,
    }

    struct Refuse;

    impl fsl_analyze::analyze::document::Negotiate for Refuse {
        fn negotiate(
            &mut self,
            _item: &fsl_analyze::analyze::ClaimItem,
            _candidates: &fsl_route::CandidateOutcome,
            _bounds: &filament_exact::Bounds,
            _storage: &filament_exact::StorageBudget,
            _cancel: &filament_exact::Cancel,
        ) -> Result<
            (
                fsl_route::routing::RouteDisposition,
                Option<fsl_analyze::analyze::DispositionDiagnostic>,
            ),
            filament_exact::Stop,
        > {
            panic!("missing package file refuses before item negotiation")
        }
    }

    impl crate::qualify::NativeAnalysis for Host {
        fn classify_expected(
            &self,
            _subject: &crate::qualification::Subject,
            _expected: &crate::qualification::Expected,
        ) -> Option<bool> {
            None
        }

        fn analyze(
            &self,
            path: &Path,
            limits: RunLimits,
            caller: &CommandLimits,
            cancel: &fsl_replay::Cancel,
        ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
            self.calls.set(self.calls.get() + 1);
            assert_eq!(
                std::fs::read(path.parent().unwrap().join("handoff/marker")).unwrap(),
                b"listed-package-input"
            );
            fsl_command::command::analyze_with_providers_and_limits(
                path,
                limits,
                caller,
                &mut Refuse,
                Vec::new(),
                &fsl_analyze::provider::ProviderOptions::default(),
                cancel,
            )
        }

        fn run_specialized(
            &self,
            _path: &Path,
            _limits: RunLimits,
            _overrides: &fsl_command::command::RequestOverrides<'_>,
            _cancel: &fsl_replay::Cancel,
        ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
            panic!("native analyze never selects specialized run")
        }
    }

    #[test]
    #[trace("FR-350-AC-27")]
    fn package_request_reaches_public_analyze_with_its_listed_handoff_files() {
        let bytes = serde_json::to_vec(&json!({
            "format":"native-analyze/1",
            "request":{"package":{"directory":"handoff"},"items":[{"claim":"Pay","kind":"global-conformance","recording":{"authority":"test","identity":"selected"}}]}
        }))
        .unwrap();
        let request_file = InputFile {
            kind: crate::qualification::InputKind::Input,
            path: "request.json".into(),
        };
        let marker = InputFile {
            kind: crate::qualification::InputKind::Bytes,
            path: "handoff/marker".into(),
        };
        let inputs = Inputs {
            files: vec![
                (&request_file, bytes.clone()),
                (&marker, b"listed-package-input".to_vec()),
            ],
            unreadable_bytes: vec![],
        };
        let host = Host::default();
        let execution = execute_recording(
            &inputs,
            &request_file,
            &bytes,
            &[],
            Some(&host),
            &fsl_replay::Cancel::new(),
        )
        .expect("the corpus adapter delegates package admission to public analyze");
        assert_eq!(host.calls.get(), 1);
        assert_eq!(execution.actual["category"], "refusal");
        assert_eq!(
            execution.actual["diagnostics"][0]["code"],
            "invalid_package"
        );
        assert_eq!(execution.actual["diagnostics"][0]["cause"], "missing-file");
        let retained: serde_json::Value =
            serde_json::from_slice(execution.bytes.as_ref().unwrap()).unwrap();
        assert_eq!(&retained, &*execution.actual);
    }
}
