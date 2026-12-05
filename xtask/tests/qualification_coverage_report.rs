// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2049: the coverage report lists every inventory capability with its
//! executed positive and refusal vector counts and its settled result.

use std::collections::BTreeSet;

use ix_trace_rs::trace;

#[path = "common/qualify_published.rs"]
mod published;

#[trace("FR-351-AC-6", "FR-352-AC-4", "FR-352-AC-7")]
#[test]
fn the_report_lists_every_inventory_capability_with_its_vector_counts() {
    let corpus = published::published_corpus_copy();
    let output = published::qualify(&["--corpus", corpus.path().to_str().unwrap()]);
    let report = published::report(&output);
    let rows = report["inventory"]
        .as_array()
        .expect("an inventory section");

    let listed = rows
        .iter()
        .map(|row| row["capability_id"].as_str().unwrap().to_owned())
        .collect::<BTreeSet<_>>();
    let inventory = filament_specification::V1_CAPABILITIES
        .iter()
        .map(|row| row.id.to_owned())
        .collect::<BTreeSet<_>>();
    assert_eq!(listed, inventory);
    assert_eq!(rows.len(), inventory.len());

    for row in rows {
        assert!(row["positive"].is_u64() && row["refusal"].is_u64());
        assert!(row["result"].is_string());
    }
    // A settled capability's counts equal its capability entry's class counts.
    for capability in report["capabilities"].as_array().unwrap() {
        let id = capability["capability_id"].as_str().unwrap();
        let row = rows.iter().find(|row| row["capability_id"] == id).unwrap();
        assert_eq!(
            row["positive"],
            capability["vector_counts"]["positive"]["executed"]
        );
        assert_eq!(
            row["refusal"],
            capability["vector_counts"]["refusal"]["executed"]
        );
    }
}

#[trace("FR-352-AC-9")]
#[test]
fn the_text_report_holds_the_same_inventory_rows() {
    let corpus = published::published_corpus_copy();
    let output = published::qualify(&["--corpus", corpus.path().to_str().unwrap(), "--text"]);
    let text = String::from_utf8(output.stdout).unwrap();
    for row in filament_specification::V1_CAPABILITIES {
        assert!(text.contains(&format!("inventory/{}: ", row.id)));
    }
}
