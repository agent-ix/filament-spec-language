// SPDX-License-Identifier: AGPL-3.0-or-later
//! Distinct lowering mode shared by qualification execution and parity.

use ix_trace_rs::implements;
use serde_json::Value;

#[implements("FR-350-AC-77", "FR-350-AC-78")]
#[ix_trace_rs::string_edge]
pub(crate) fn selects(document: &Value) -> bool {
    document.get("format").and_then(Value::as_str)
        == Some(fsl_foundation::wire_format::WireFormat::RunRequest.as_str())
        && document
            .get("request")
            .is_some_and(|request| request.get("tl_lowering").is_some())
}

#[implements("FR-350-AC-78")]
#[ix_trace_rs::string_edge]
pub(crate) fn admits_subset(document: &Value) -> bool {
    let (Some(envelope), Some(request)) = (
        document.as_object(),
        document.get("request").and_then(Value::as_object),
    ) else {
        return false;
    };
    selects(document)
        && request.get("tl_lowering").is_some_and(Value::is_object)
        && envelope
            .keys()
            .all(|key| matches!(key.as_str(), "format" | "request"))
        && request
            .get("program")
            .and_then(Value::as_object)
            .is_some_and(|program| {
                program.len() == 1 && program.get("source").is_some_and(Value::is_object)
            })
        && request.keys().all(|key| {
            matches!(
                key.as_str(),
                "models"
                    | "program"
                    | "limits"
                    | "integer_division"
                    | "libraries"
                    | "refinement_internals"
                    | "extensions"
                    | "clocks"
                    | "tl_lowering"
            )
        })
}

#[implements("FR-350-AC-78")]
pub(crate) fn references(document: &Value) -> Vec<String> {
    let mut references = Vec::new();
    if let Some(initial) = document
        .pointer("/request/tl_lowering/cross_evaluate/initial")
        .and_then(Value::as_str)
    {
        references.push(initial.to_owned());
    }
    references
}
