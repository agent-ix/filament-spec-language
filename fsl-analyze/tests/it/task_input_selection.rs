// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public frontend regression for an unselected admitted task conversion fault.

use fsl_eval::simulation::model::PackageModelInput;
use fsl_package::{BarePackage, BareSupply, TaskInputRefusal, V2ReadLimits};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;

fn replace_priority(term: &mut serde_json::Value) -> usize {
    use serde_json::{json, Value};
    if term["term"] == "binding" && term["name"] == "priority" {
        assert_eq!(term["value"]["term"], "literal");
        assert_eq!(term["value"]["value"], "1");
        term["value"]["value"] = json!("18446744073709551616");
        return 1;
    }
    match term {
        Value::Object(members) => members.values_mut().map(replace_priority).sum(),
        Value::Array(members) => members.iter_mut().map(replace_priority).sum(),
        _ => 0,
    }
}

/// The source checker rejects this priority. Only the unselected control
/// compares source semantics; the selected case is a strict-package adverse.
#[trace("FR-940-AC-76")]
#[test]
fn local_task_conversion_refusal_preserves_required_and_optional_siblings() {
    use crate::analyze_cli_support::{
        analyze, label, package_selection, request_over, Workspace, HANDOFF,
    };
    use fsl_package::{ReadEqualityRows, ReadIdentityRows};
    use serde_json::{json, Value};
    let workspace = Workspace::new("task-local-conversion");
    let items = json!([
        {"claim": "IndependentClaim", "required": true},
        {"claim": "IndependentClaim", "required": false}
    ]);
    let path = request_over(
        &workspace,
        &super::fixture::unit(1, 2),
        &crate::zone_search::rpc_document(),
        &[crate::analyze_family_support::rpc_snapshot()],
        json!({"items": items}),
    );
    let source = analyze(&path);
    assert_eq!(source.exit, 0, "{}", source.document());
    let request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let (mut selected, package) = package_selection(&workspace, &request["request"]);
    let model = crate::zone_search::rpc_document();
    let packages =
        fsl_model_intake::package_input([model.as_slice()], fixture_bounds(), fixture_storage())
            .expect("original RPC model");
    let original_package =
        fsl_package::admit_checked_package(&package, &packages, V2ReadLimits::fixture())
            .expect("original genuine package");
    let graph = original_package.resolved_graph();
    let ids: Vec<_> = graph
        .nodes
        .iter()
        .map(|node| node.node_id.clone())
        .collect();
    let keys = fsl_package_base::wire_id::WireGraph::with_operand_rows(
        &ids,
        &graph.operand_rows,
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let declaration = original_package
        .claim_names()
        .unwrap()
        .iter()
        .find(|row| row.name.as_ref() == "TaskClaim")
        .expect("authentic task occurrence");
    let target = keys
        .key(
            &declaration.declaration,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("original task structural identity");
    let mut wire: Value = serde_json::from_slice(&package).unwrap();
    let at = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .find_map(|(at, node)| {
            let id: filament_contract_model::CheckedNodeId =
                serde_json::from_value(node["node_id"].clone()).unwrap();
            (keys
                .key_in_row(at, &id, fixture_bounds(), fixture_storage())
                .expect("the admitted task row identity fits fixture bounds")
                == target)
                .then_some(at)
        })
        .expect("the exact authenticated task node, resolving its own operand row");
    assert_eq!(
        replace_priority(&mut wire["semantic_graph"]["nodes"][at]["body"]),
        1
    );
    let bytes = serde_json::to_vec(&wire).unwrap();
    let admitted = fsl_package::admit_checked_package(&bytes, &packages, V2ReadLimits::fixture())
        .expect("exact integer beyond native u64 remains a strictly admitted task fact");
    let original_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, original_storage) =
        V2ReadLimits::fixture().execution_resources(original_bounds.cancel());
    let identities = ReadIdentityRows::read(
        &std::fs::read(workspace.path(&format!("{HANDOFF}/identities.json"))).unwrap(),
        &admitted,
        original_bounds,
        &original_storage,
    )
    .expect("original genuine identities still join");
    let equality = ReadEqualityRows::read(
        &std::fs::read(workspace.path(&format!("{HANDOFF}/equality.json"))).unwrap(),
        &admitted,
        original_bounds,
        &original_storage,
    )
    .expect("original genuine equality witnesses");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            original_bounds,
            &original_storage,
        )
        .expect("authentic source-free task supply");
    let direct = PackageModelInput::of_bounded(
        &bare,
        &packages,
        ModelNormalizationLimits::default(),
        original_bounds,
        &original_storage,
    );
    assert!(
        matches!(
            direct,
            Err(fsl_eval::simulation::model::PendingPackageForm::Task(failure))
                if matches!(failure.as_ref(), TaskInputRefusal::Task(fsl_semantics::source::PackageTaskRefusal::Priority))
        ),
        "the ordinary direct API retains its original typed native conversion refusal"
    );
    workspace.write(&format!("{HANDOFF}/checked-package.json"), &bytes);
    std::fs::remove_file(workspace.path("program.fsl")).unwrap();
    std::fs::remove_dir_all(workspace.path(&format!("{HANDOFF}/sources"))).unwrap();
    let unselected = analyze(
        &workspace.write(
            "unselected-package.json",
            json!({"format":"native-analyze/1","request":selected})
                .to_string()
                .as_bytes(),
        ),
    );
    assert_eq!(unselected.document(), source.document());
    assert_eq!(unselected.exit, source.exit);
    selected["items"] = json!([
        {"claim": "IndependentClaim", "required": true},
        {"claim": "TaskClaim", "backend": "en-6", "required": true},
        {"claim": "IndependentClaim", "required": false}
    ]);
    let package = analyze(
        &workspace.write(
            "selected-package.json",
            json!({"format":"native-analyze/1","request":selected})
                .to_string()
                .as_bytes(),
        ),
    );
    let document = package.document();
    assert_eq!(package.exit, 20, "{document}");
    assert_eq!(
        document["items"].as_array().map(Vec::len),
        Some(3),
        "{document}"
    );
    assert_eq!(label(&document["items"][0]), "proved", "{document}");
    assert_eq!(label(&document["items"][2]), "proved", "{document}");
    assert_eq!(
        document["items"][1]["record"]["diagnostic"]["code"], "invalid_runtime_input",
        "{document}"
    );
    assert_eq!(
        document["items"][1]["record"]["diagnostic"]["cause"], "invalid-value",
        "{document}"
    );
    assert!(
        document["items"][1]["record"]["diagnostic"]["detail"]["message"]
            .as_str()
            .is_some_and(|message| message.contains("priority")),
        "{document}"
    );
}
