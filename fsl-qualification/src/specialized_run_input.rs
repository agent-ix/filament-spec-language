// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-350: the shared source-backed specialized native-run selection boundary.

use ix_trace_rs::implements;
use serde_json::Value;

/// Whether a native request names a recognized specialized run family.
/// This identifies the intake route; it does not admit the request's members.
#[implements("FR-350-AC-37", "FR-350-AC-42", "FR-567-AC-14")]
#[ix_trace_rs::string_edge]
pub fn selects(document: &Value) -> bool {
    document.get("format").and_then(Value::as_str)
        == Some(fsl_foundation::wire_format::WireFormat::RunRequest.as_str())
        && document.get("request").is_some_and(|request| {
            request.get("model_based_test").is_some()
                || request.get("verification_plan").is_some()
                || request.get("synthesis").is_some()
        })
}

/// Whether the request selects exactly one source-backed specialized family.
/// The selected product reader owns scalar admission and genuine refusals;
/// this boundary excludes other run families and package-based execution.
#[implements("FR-350-AC-37", "FR-350-AC-42")]
#[ix_trace_rs::string_edge]
pub fn admits_subset(document: &Value) -> bool {
    let Some(envelope) = document.as_object() else {
        return false;
    };
    let Some(request) = document.get("request").and_then(Value::as_object) else {
        return false;
    };
    selects(document)
        && envelope
            .keys()
            .all(|name| matches!(name.as_str(), "format" | "request"))
        && ["model_based_test", "verification_plan", "synthesis"]
            .into_iter()
            .filter(|name| request.contains_key(*name))
            .count()
            == 1
        && request.contains_key("program")
        && request.keys().all(|name| {
            matches!(
                name.as_str(),
                "models"
                    | "program"
                    | "limits"
                    | "integer_division"
                    | "libraries"
                    | "refinement_internals"
                    | "extensions"
                    | "clocks"
                    | "requirements"
                    | "require_certified"
                    | "model_based_test"
                    | "verification_plan"
                    | "synthesis"
            )
        })
        && request
            .get("verification_plan")
            .is_none_or(|plan| plan.get("execute").and_then(Value::as_bool) != Some(false))
}

/// The specialized members whose string values name dependent input files.
/// Other file provisions are collected by the shared listed-input staging
/// operation. A malformed scalar stays with the product's strict reader.
#[implements("FR-350-AC-37")]
#[ix_trace_rs::string_edge]
pub fn references(document: &Value) -> Vec<String> {
    [
        "/request/model_based_test/initial",
        "/request/verification_plan/initial",
        "/request/verification_plan/universe_snapshot",
        "/request/synthesis/initial",
    ]
    .into_iter()
    .filter_map(|pointer| {
        document
            .pointer(pointer)
            .and_then(Value::as_str)
            .map(str::to_owned)
    })
    .collect()
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::{admits_subset, references, selects};

    #[test]
    #[trace("FR-350-AC-37")]
    fn specialized_selection_is_exclusive_and_source_backed() {
        for selector in ["model_based_test", "verification_plan", "synthesis"] {
            let mut document = json!({"format":"native-run/2", "accounting_policy":"filament.value.accounting/v2", "request":{
                "models":[], "program":{"source":{"file":"unit.native"}}, selector:{}
            }});
            assert!(selects(&document));
            assert!(admits_subset(&document));
            document["request"]["call"] = json!({});
            assert!(!admits_subset(&document));
            document["request"].as_object_mut().unwrap().remove("call");
            document["request"]["package"] = json!({"file":"package.json"});
            assert!(!admits_subset(&document));
        }
        let mixed = json!({"format":"native-run/2","accounting_policy":"filament.value.accounting/v2","request":{
            "program":{}, "model_based_test":{},"verification_plan":{}
        }});
        assert!(!admits_subset(&mixed));
        let emit_only = json!({"format":"native-run/2","accounting_policy":"filament.value.accounting/v2","request":{
            "program":{}, "verification_plan":{"execute":false,"emit":true}
        }});
        assert!(!admits_subset(&emit_only));
    }

    #[test]
    #[trace("FR-350-AC-37")]
    fn closure_keeps_initial_and_universe_paths_and_ignores_inline_values() {
        let document = json!({"request":{"verification_plan":{
            "initial":"state/start.json", "universe_snapshot":"state/universe.json"
        }}});
        assert_eq!(
            references(&document),
            ["state/start.json", "state/universe.json"]
        );
        assert!(references(&json!({"request":{"model_based_test":{"initial":{}}}})).is_empty());
    }
}
