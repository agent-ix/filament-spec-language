// SPDX-License-Identifier: AGPL-3.0-or-later
//! The closed native request subset shared by corpus execution and parity.

use ix_trace_rs::implements;
use serde_json::Value;

/// Whether a native request selects one source function call or clause within the
/// corpus adapter's supported subset. The product reader still owns admission
/// of each field's value; this guard prevents another run family taking over.
#[implements("FR-350-AC-26", "FR-563-AC-17")]
#[ix_trace_rs::string_edge]
pub fn admits_subset(document: &Value) -> bool {
    let Some(envelope) = document.as_object() else {
        return false;
    };
    let Some(request) = document.get("request").and_then(Value::as_object) else {
        return false;
    };
    envelope
        .keys()
        .all(|name| matches!(name.as_str(), "format" | "request"))
        && document.get("format").and_then(Value::as_str)
            == Some(fsl_foundation::wire_format::WireFormat::RunRequest.as_str())
        && request.contains_key("call") != request.contains_key("clause")
        && request.keys().all(|name| {
            matches!(
                name.as_str(),
                "models"
                    | "program"
                    | "package"
                    | "limits"
                    | "call"
                    | "clause"
                    | "integer_division"
                    | "libraries"
                    | "refinement_internals"
                    | "extensions"
                    | "clocks"
            )
        })
        && document["request"]["call"].get("requirements").is_none()
}
