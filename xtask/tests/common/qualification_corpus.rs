// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stable fixture shaping for qualification gate tests.

use std::path::Path;

use serde_json::Value;

/// Retains the published formatter cases and clears results for vectors
/// removed from the fixture. Tests add their own synthetic cases after this
/// step.
pub(super) fn retain_formatter_case(fixtures: &Path) {
    let corpus_path = fixtures.join("complete-v1.json");
    let mut corpus: Value =
        serde_json::from_slice(&std::fs::read(&corpus_path).expect("the published corpus fixture"))
            .expect("the published corpus is JSON");

    let formatters = corpus["vectors"]
        .as_array()
        .expect("published vectors")
        .iter()
        .filter(|vector| {
            matches!(
                vector["id"].as_str(),
                Some("V1-TOOL-004-positive-format" | "V1-TOOL-004-refusal-format-invalid-syntax")
            )
        })
        .cloned()
        .collect::<Vec<_>>();
    assert_eq!(
        formatters.len(),
        2,
        "the pinned corpus has both formatter classes"
    );
    let mut formatters = formatters;
    let refusal = formatters
        .iter_mut()
        .find(|vector| vector["class"] == "refusal")
        .expect("the pinned corpus has the formatter refusal vector");
    refusal["expected"]["details"]["locus"]["source"]["identity"] =
        serde_json::json!("inputs/tool-invalid.native");
    let capability = corpus["coverage"]["primary"]
        .as_array()
        .expect("primary coverage rows")
        .iter()
        .find(|capability| capability["capability_id"] == "V1-TOOL-004")
        .expect("the pinned corpus has formatter coverage")
        .clone();
    corpus["vectors"] = serde_json::json!(formatters);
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
