// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2049: the coverage report lists every inventory capability with its
//! executed positive and refusal vector counts and its settled result.

use ix_trace_rs::trace;

#[path = "common/qualify_fixture.rs"]
mod fixture;

#[trace("FR-352-AC-4")]
#[test]
fn the_report_lists_every_inventory_capability_with_its_class_counts() {
    let fixture = fixture::fixture();
    let (_, report) = fixture::run(&fixture);
    let rows = report["inventory"]
        .as_array()
        .expect("an inventory section");
    assert_eq!(rows.len(), filament_specification::V1_CAPABILITIES.len());
    for inventory in filament_specification::V1_CAPABILITIES {
        assert!(
            rows.iter().any(|row| row["capability_id"] == inventory.id),
            "{} is listed",
            inventory.id
        );
    }

    // The fixture authors one positive and one refusal vector for one capability.
    let formatter = rows
        .iter()
        .find(|row| row["capability_id"] == "V1-BACK-025")
        .unwrap();
    assert_eq!(formatter["positive"], 1);
    assert_eq!(formatter["refusal"], 1);
    assert_eq!(formatter["result"], "passed");
    let counts = &report["capabilities"][0]["vector_counts"]["positive"];
    assert_eq!(counts["selected"], 1);
    assert_eq!(counts["executed"], 1);
    assert_eq!(counts["unexecuted"], 0);

    // A capability the corpus has no primary row for is listed as such.
    let other = rows
        .iter()
        .find(|row| row["capability_id"] != "V1-BACK-025")
        .unwrap();
    assert_eq!(other["result"], "missing-primary");
    assert_eq!(other["positive"], 0);
}
