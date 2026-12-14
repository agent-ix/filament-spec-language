// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source/package task input parity through the ordinary request front end.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, label, package_selection, request_over, Workspace};

#[path = "task_product_input_fixture.rs"]
mod fixture;

fn paired(name: &str, work: u32, deadline: u32, items: Value) -> (Value, i32) {
    let workspace = Workspace::new(name);
    let path = request_over(
        &workspace,
        &fixture::unit(work, deadline),
        &crate::zone_search::rpc_document(),
        &[crate::analyze_family_support::rpc_snapshot()],
        json!({"items": items}),
    );
    let source = analyze(&path);
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("request JSON");
    let (selected, _) = package_selection(&workspace, &request["request"]);
    std::fs::remove_file(workspace.path("program.fsl")).expect("remove source");
    std::fs::remove_dir_all(workspace.path("handoff/sources")).expect("remove handoff sources");
    let package = analyze(
        &workspace.write(
            "task-package.json",
            json!({"format": "native-analyze/1", "request": selected})
                .to_string()
                .as_bytes(),
        ),
    );
    assert_eq!(
        package.document(),
        source.document(),
        "equal task item documents"
    );
    assert_eq!(package.exit, source.exit, "equal task process exits");
    (package.document(), package.exit)
}

#[trace("FR-940-AC-76")]
#[test]
fn admitted_task_product_proves_after_source_removal() {
    let (document, exit) = paired(
        "task-input-proved",
        1,
        2,
        json!([{"claim": "TaskClaim", "backend": "en-6"}]),
    );
    assert_eq!(exit, 0, "{document}");
    let item = &document["items"][0];
    assert_eq!(label(item), "proved", "{item}");
    assert_eq!(item["record"]["basis"]["type"], "zone-certified", "{item}");
    assert_eq!(item["record"]["certification"], "certified", "{item}");
}

#[trace("FR-940-AC-76")]
#[test]
fn admitted_task_product_replays_a_missed_deadline_after_source_removal() {
    let (document, exit) = paired(
        "task-input-missed",
        3,
        1,
        json!([{"claim": "TaskClaim", "backend": "en-6"}]),
    );
    assert_eq!(exit, 10, "{document}");
    let item = &document["items"][0];
    assert_eq!(label(item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}

#[trace("FR-940-AC-76")]
#[test]
fn admitted_task_product_preserves_independent_required_and_optional_siblings() {
    let (document, exit) = paired(
        "task-input-siblings",
        3,
        1,
        json!([
            {"claim": "IndependentClaim", "required": true},
            {"claim": "TaskClaim", "backend": "en-6", "required": true},
            {"claim": "IndependentClaim", "required": false}
        ]),
    );
    assert_eq!(exit, 10, "{document}");
    let items = document["items"].as_array().expect("ordered sibling items");
    assert_eq!(
        items.iter().map(label).collect::<Vec<_>>(),
        ["proved", "refuted", "proved"]
    );
}

#[trace("FR-940-AC-76")]
#[test]
fn admitted_task_product_retains_original_exhausted_work_bounds() {
    let (document, exit) = paired(
        "task-input-work",
        1,
        2,
        json!([{
            "claim": "TaskClaim", "backend": "en-6",
            "temporal": {"limits": {"max_task_product_work": 1, "max_check_work": 1}}
        }]),
    );
    assert_eq!(exit, 22, "{document}");
    assert_eq!(label(&document["items"][0]), "incomplete", "{document}");
}
