// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl run` of a refuted Boolean clause names the members it read.

use super::run_friction::{boolean, integer, request, run_text};
use filament_semantic_value::catalog::Category;
use ix_trace_rs::trace;
use serde_json::{json, Value};

/// QSL-4973: a refuted Boolean clause reports each member it read and the
/// value the snapshot gave it.
#[test]
#[trace("FR-266-AC-5")]
fn a_refuted_boolean_clause_names_the_members_it_read() {
    let directory = tempfile::tempdir().unwrap();
    let path = request(
        directory.path(),
        "CloseAfterMerge",
        json!({"merged": boolean(false), "closed": boolean(true), "last_push_at": integer(1)}),
    );
    let (exit, text, outcome) = run_text(&path);
    assert_eq!(exit, Category::Violation.exit_code(), "{outcome}");
    let members = &outcome["items"][0]["witness"]["members"];
    assert_eq!(
        members,
        &json!([
            {"member": "closed", "value": {"boolean": true}},
            {"member": "merged", "value": {"boolean": false}}
        ]),
        "{outcome}"
    );
    assert!(
        text.contains("witness: self.closed = true, self.merged = false"),
        "{text}"
    );
}
