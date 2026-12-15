// SPDX-License-Identifier: AGPL-3.0-or-later
//! Listed native clause requests and complete public runtime outcomes.

use std::cell::Cell;
use std::collections::BTreeMap;

use fsl_command::command::{self, RequestOverrides};
use fsl_foundation::SettingName;
use ix_trace_rs::implements;
use serde_json::Value;

use super::{Execution, Failure, InputFile, InputKind, Inputs};

/// Whether `label` names a native run, analyze or monitor request mode.
#[implements("FR-350-AC-34")]
pub(super) fn is_native_request_label(label: &str) -> bool {
    use fsl_foundation::wire_format::WireFormat;
    [
        WireFormat::RunRequest,
        WireFormat::AnalyzeRequest,
        WireFormat::MonitorRequest,
    ]
    .iter()
    .any(|mode| mode.as_str() == label)
}

#[implements("FR-350-AC-26", "FR-350-AC-27", "FR-350-AC-34")]
#[ix_trace_rs::string_edge]
pub(super) fn request<'a>(
    inputs: &'a Inputs<'_>,
    format: fsl_foundation::wire_format::WireFormat,
) -> Result<Option<(&'a InputFile, &'a [u8])>, Failure> {
    let mut request = None;
    for (file, bytes) in &inputs.files {
        if file.kind != InputKind::Input {
            continue;
        }
        let document = fsl_foundation::unique_json::read(bytes)
            .map_err(|message| Failure::decode(&file.path, message))?;
        let selected = document.get("format").and_then(Value::as_str);
        if selected != Some(format.as_str()) {
            if selected.is_some_and(is_native_request_label) {
                return Err(Failure::decode(
                    "/input/files",
                    "native request mode does not match the vector operation",
                ));
            }
            continue;
        }
        if request.is_some() {
            return Err(Failure::decode(
                "/input/files",
                "more than one native request",
            ));
        }
        request = Some((*file, bytes.as_slice()));
    }
    if request.is_some()
        && inputs
            .files
            .iter()
            .any(|(file, _)| file.kind == InputKind::Call)
    {
        return Err(Failure::decode(
            "/input/files",
            "native request and call input are ambiguous",
        ));
    }
    Ok(request)
}

#[implements("FR-287-AC-15")]
#[implements("FR-350-AC-26")]
#[implements("FR-350-AC-86")]
#[ix_trace_rs::string_edge]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    operands: &[String],
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    let document = fsl_foundation::unique_json::read(bytes)
        .map_err(|message| Failure::decode("/input/files", message))?;
    if !crate::native_run_input::admits_subset(&document) {
        return Err(Failure::decode("/request", "native qualification input must select one call or clause without analysis requirements"));
    }
    let request = super::object(&document["request"], "/request")?;
    let mut references = Vec::new();
    if request.contains_key("clause") {
        let observations = super::object(
            &document["request"]["clause"]["observations"],
            "/request/clause/observations",
        )?;
        for value in observations.values() {
            references.push(super::text(value, "/request/clause/observations")?.to_owned());
        }
    }
    if let Some(snapshot) = document["request"]["call"].get("snapshot") {
        references.push(super::text(snapshot, "/request/call/snapshot")?.to_owned());
    }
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
    let negotiation = NoAnalysis(Cell::new(false));
    let result = command::run(&fsl_command::command::RunRequest {
        cancel: Some(cancel),
        execution_cancel: Some(cancel),
        overrides,
        ..fsl_command::command::RunRequest::new(&directory.path().join(&file.path), &negotiation)
    });
    if negotiation.0.get() {
        return Err(Failure::decode(
            "/request",
            "analysis negotiation is outside the qualification request subset",
        ));
    }
    let outcome = match result {
        Ok(result) => result
            .outcome
            .ok_or_else(|| Failure::decode("", "run route returned no lifecycle outcome"))?,
        Err(error) => error.outcome_document(),
    };
    let partition = super::partition(outcome.category());
    let bytes = fsl_command::outcome_format::outcome_document_bytes(&outcome)
        .map_err(|error| Failure::decode("", error.to_string()))?;
    let actual = fsl_foundation::unique_json::read(&bytes)
        .map_err(|message| Failure::decode("", message))?;
    Ok(Execution {
        actual,
        bytes: Some(bytes),
        partition,
    })
}

// Supported requests never negotiate. If a product route adds a negotiation
// path, record it and reject the execution rather than silently qualifying it.
pub(super) struct NoAnalysis(pub(super) Cell<bool>);

impl fsl_analyze::analyze::document::Negotiate for NoAnalysis {
    #[implements("FR-350-AC-26")]
    fn negotiate(
        &self,
        _item: &fsl_analyze::analyze::ClaimItem,
        _candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::RouteDisposition,
        Option<fsl_analyze::analyze::DispositionDiagnostic>,
    ) {
        self.0.set(true);
        (fsl_route::routing::RouteDisposition::InvalidRequest, None)
    }
}
