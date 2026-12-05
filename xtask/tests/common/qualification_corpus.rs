// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stable fixture shaping for qualification gate tests.

use std::path::Path;

use serde_json::Value;

/// Retains the published formatter case, authors the refusal vector the
/// capability requires (FSpec-FR-311-AC-5, FSpec-FR-336-AC-18, FR-350-AC-48)
/// without selecting it, and clears results for vectors removed
/// from the fixture. Tests add their own synthetic cases after this step.
pub(super) fn retain_formatter_case(fixtures: &Path) {
    let corpus_path = fixtures.join("complete-v1.json");
    let mut corpus: Value =
        serde_json::from_slice(&std::fs::read(&corpus_path).expect("the published corpus fixture"))
            .expect("the published corpus is JSON");

    let formatter = corpus["vectors"]
        .as_array()
        .expect("published vectors")
        .iter()
        .find(|vector| vector["id"] == "V1-TOOL-004-positive-format")
        .expect("the pinned corpus has the formatter vector")
        .clone();
    let capability = corpus["coverage"]["primary"]
        .as_array()
        .expect("primary coverage rows")
        .iter()
        .find(|capability| capability["capability_id"] == "V1-TOOL-004")
        .expect("the pinned corpus has formatter coverage")
        .clone();
    // The published refusal vector V1-TOOL-004-refusal-format-invalid-syntax
    // expects locus source identity `example`; FSL reports the input path, as
    // every sibling vector expects. The authored copy is therefore not
    // selected (its applicability excludes its subject's consumer type), so
    // the executed vectors stay the formatter positive.
    let mut refusal = corpus["vectors"]
        .as_array()
        .expect("published vectors")
        .iter()
        .find(|vector| vector["id"] == "V1-TOOL-004-refusal-format-invalid-syntax")
        .expect("the pinned corpus has the formatter refusal vector")
        .clone();
    refusal["id"] = serde_json::json!("V1-TOOL-004-authored-refusal");
    refusal["applicability"] = serde_json::json!({"consumer_types": ["monitor"]});
    corpus["vectors"] = serde_json::json!([formatter, refusal]);
    corpus["coverage"]["primary"] = serde_json::json!([capability]);
    corpus["coverage"]["consumer_rollups"] = serde_json::json!([{
        "consumer_type": "tool",
        "capability_ids": ["V1-TOOL-004"]
    }]);
    corpus["coverage"]["criteria_rollups"] = serde_json::json!([]);
    corpus["results"] = serde_json::json!([]);

    let bytes = serde_json_canonicalizer::to_vec(&corpus).expect("canonical corpus");
    std::fs::write(&corpus_path, bytes).expect("write canonical corpus");
}
