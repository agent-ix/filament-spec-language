// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-331 BP-80 over the pinned provider schema and published vectors.

use crate::provider_schema_support::{assert_valid, provider_definition};
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn document(vectors: &Value, name: &str) -> Value {
    vectors["positive"]
        .as_array()
        .unwrap()
        .iter()
        .find(|vector| vector["name"] == name)
        .unwrap_or_else(|| panic!("missing provider vector {name}"))["document"]
        .clone()
}

#[test]
#[trace("FSpec-FR-331-AC-75")]
fn global_search_options_require_a_protocol_and_exclude_recording_and_compensation() {
    let vectors = crate::published_fspec::json("proposals/backend-provider-v1/vectors.json");
    let schema = provider_definition("RequestItem");
    for name in [
        "global-conformance-search-request",
        "global-conformance-deadlock-request",
        "global-conformance-unconfigured-search-request",
    ] {
        let mut item = document(&vectors, name)["request"]["items"][0].clone();
        assert_valid(&schema, &item, name);
        item["options"] = json!({"recording":"review-history"});
        assert!(!schema.is_valid(&item));
        item.as_object_mut().unwrap().remove("options");
        item["temporal"]["subject"]
            .as_object_mut()
            .unwrap()
            .remove("protocol");
        assert!(!schema.is_valid(&item), "{name}");
    }
    let compensation = document(&vectors, "global-conformance-compensation-request");
    let search = document(&vectors, "global-conformance-search-request");
    let base = &compensation["request"]["items"][0];
    assert_valid(&schema, base, "lowered compensation limit");
    for option in ["fingerprint", "spill_memory_ceiling_bytes"] {
        let mut changed = base.clone();
        changed[option] = search["request"]["items"][0][option].clone();
        assert!(!schema.is_valid(&changed), "{option}");
    }
}

#[test]
#[trace("FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
fn global_search_causes_are_excluded_from_unrelated_result_kinds() {
    let vectors = crate::published_fspec::json("proposals/backend-provider-v1/vectors.json");
    let schema = provider_definition("Result");
    for (name, cause) in [
        (
            "global-conformance-fingerprint-clean",
            "fingerprint-collision-bound",
        ),
        ("global-conformance-spill-reached", "limit-reached"),
        ("global-conformance-spill-failed", "spill-storage-failed"),
    ] {
        let mut result = document(&vectors, name)["results"][0].clone();
        assert_eq!(result["cause"]["type"], cause);
        assert_eq!(result["kind"], "global-conformance");
        assert_valid(&schema, &result, name);
        result["kind"] = json!("value-validity");
        assert!(!schema.is_valid(&result), "{name}");
    }
}
