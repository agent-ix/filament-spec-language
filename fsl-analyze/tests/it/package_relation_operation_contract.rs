// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-397's generated relation operation-contract item is read from package forms.

use fsl_semantics::check::Capability;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, label, package_selection, request_over, Workspace, HANDOFF,
};
use crate::graph_world::{config_version, CONFIG_CONTRACT};

const BOUND_RELATION: &str = "abstraction A using v {\n\
    type Config::ConfigVersion to \"store::Version\" { versionNumber to \"number\"; };\n\
    population Config::config_history to \"store::history\";\n\
    operation Config::ConfigVersion::attemptUpdate to \"store::update\" receiver \"self\" ();\n\
}\n";

const RELATION: &str = "relation Det using t over (x: Config::ConfigVersion::attemptUpdate, y: Config::ConfigVersion::attemptUpdate) {\n\
    pre(x.self.versionNumber) = pre(y.self.versionNumber) implies x.self.versionNumber = y.self.versionNumber\n\
}\n";

fn config_snapshot(value: i64) -> Vec<u8> {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "start"},
        "observation": "current",
        "model": {"identity": "test/config"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{
            "population": "ix://test/config/config_history",
            "complete": true,
            "objects": [{
                "key": "a",
                "type": "ix://test/config/ConfigVersion",
                "fields": {"versionNumber": {"integer": value.to_string()}},
            }],
        }],
    })
    .to_string()
    .into_bytes()
}

fn relation_request(ws: &Workspace) -> std::path::PathBuf {
    relation_request_with_binding(ws, true)
}

fn relation_request_with_binding(ws: &Workspace, bound: bool) -> std::path::PathBuf {
    let abstraction = if bound { BOUND_RELATION } else { "" };
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile m = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.infinite-trace/v1\";\n\
         model Config = \"test/config\";\n\
         {CONFIG_CONTRACT}{abstraction}{RELATION}"
    );
    request_over(
        ws,
        &unit,
        &config_version().document(),
        &[config_snapshot(0)],
        json!({"items": [
            {"claim": "Det", "kind": "temporal-satisfaction"},
            {"claim": "Det", "kind": "operation-contract"},
        ]}),
    )
}

fn operation_contract_node_for_owner(wire: &Value, owner_claim: &Value) -> bool {
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("the emitted package has semantic nodes");
    let owner_index = nodes
        .iter()
        .position(|node| node["node_id"] == owner_claim["node"])
        .expect("the relation claim identifies its emitted owner node");
    let role = owner_claim["occurrence"]["role"]
        .as_str()
        .expect("the relation claim has an occurrence role");
    let ordinal = owner_claim["occurrence"]["ordinal"]
        .as_u64()
        .expect("the relation claim has an occurrence ordinal")
        .to_string();

    nodes.iter().any(|node| {
        let path = node["node_id"]["path"].as_array();
        node["node_tag"] == "claim"
            && node["semantic_form"] == "operation_contract"
            && path.is_some_and(|path| {
                path.get(0) == Some(&json!("claim"))
                    && path.get(1) == Some(&json!("operation_contract"))
                    && path.get(2) == Some(&json!({"node": owner_index}))
                    && path.get(3) == Some(&json!(role))
                    && path.get(4) == Some(&json!(ordinal))
            })
    })
}

/// The generated code claim shares the relation occurrence key with its model
/// claim; its operation-contract kind distinguishes the obligation. The
/// package route obtains that item from the relation form and preserves the
/// source result without an FR-825 requirement row or record node.
#[trace("FR-940-AC-53", "FSpec-FR-397-AC-4", "FSpec-FR-485-AC-8")]
#[test]
fn generated_relation_operation_contract_is_equal_from_package_forms() {
    let ws = Workspace::new("relation-operation-contract-package");
    let path = relation_request(&ws);
    let source = analyze(&path);
    assert_eq!(source.document()["items"].as_array().map(Vec::len), Some(2));
    assert!(
        source.item(0)["record"].is_object(),
        "the temporal model item settles: {}",
        source.document()
    );
    assert_eq!(
        label(&source.item(1)),
        "unsupported",
        "{}",
        source.document()
    );
    assert_eq!(
        source.item(1)["record"]["cause"]["refusal"],
        "no-implementation-engine",
        "{}",
        source.document()
    );

    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the source request is written"))
            .expect("the source request is JSON");
    let (members, bytes) = package_selection(&ws, &request["request"]);
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF))
        .expect("the source handoff compiles");
    let graph = compiled.checked().graph();
    let [relation] = graph.step_relations() else {
        panic!("the checked source has one relation");
    };
    let occurrence = relation
        .occurrence()
        .expect("the relation has an occurrence");
    let requirements = graph.requirements();
    assert!(
        requirements
            .get_kind(occurrence, Capability::TemporalSatisfaction)
            .is_some(),
        "the relation occurrence owns its model claim"
    );
    assert!(
        requirements
            .get_kind(occurrence, Capability::OperationContract)
            .is_some(),
        "the same occurrence owns the code claim with a distinct item kind"
    );
    let code_elements = graph
        .item_elements(occurrence)
        .expect("the generated relation code claim has item references")
        .expect("the checked relation code references admitted model elements");
    assert!(
        code_elements.is_empty(),
        "the source code claim's checked item-element set is empty: {code_elements:?}"
    );
    let wire: Value = serde_json::from_slice(&bytes).expect("the emitted package is JSON");
    let rows = wire["requirement_items"]
        .as_array()
        .expect("the emitted package has requirement rows");
    let relation_model_row = rows
        .iter()
        .find(|row| row["kind"] == "temporal-satisfaction")
        .expect("the relation model claim has its source-owned row");
    let relation_claim = &relation_model_row["claim"];
    assert!(
        rows.iter()
            .all(|row| { row["kind"] != "operation-contract" || row["claim"] != *relation_claim }),
        "the generated item has no requirement row for its relation owner/occurrence: {rows:?}"
    );
    assert!(
        !operation_contract_node_for_owner(&wire, relation_claim),
        "the generated item has no operation-contract node for its relation owner/occurrence"
    );

    std::fs::remove_file(ws.path("program.fsl")).expect("the source file is removed");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("the handoff sources are removed");
    let package = analyze(
        &ws.write(
            "package-analyze.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(
        package.stdout, source.stdout,
        "the full package result matches"
    );
}

/// An unbound execution has no generated operation-contract obligation on either route.
#[trace("FR-940-AC-53", "FSpec-FR-397-AC-4", "FSpec-FR-485-AC-8")]
#[test]
fn unbound_relation_has_no_generated_operation_contract_item() {
    let ws = Workspace::new("unbound-relation-operation-contract-package");
    let path = relation_request_with_binding(&ws, false);
    let source = analyze(&path);
    let source_document = source.document();
    let source_items = source_document["items"].as_array().expect("source items");
    let source_contract = source_items
        .iter()
        .find(|item| item["request"]["kind"] == "operation-contract")
        .expect("the explicit operation-contract request has a source result");

    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the source request is written"))
            .expect("the source request is JSON");
    let (members, _) = package_selection(&ws, &request["request"]);
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF))
        .expect("the source handoff compiles");
    let graph = compiled.checked().graph();
    let [relation] = graph.step_relations() else {
        panic!("the checked source has one relation");
    };
    let occurrence = relation
        .occurrence()
        .expect("the relation has an occurrence");
    assert!(
        graph
            .requirements()
            .get_kind(occurrence, Capability::OperationContract)
            .is_none(),
        "the unbound relation has no generated source code claim"
    );

    std::fs::remove_file(ws.path("program.fsl")).expect("the source file is removed");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("the handoff sources are removed");
    let package = analyze(
        &ws.write(
            "package-analyze.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    let package_document = package.document();
    let package_items = package_document["items"].as_array().expect("package items");
    let package_contract = package_items
        .iter()
        .find(|item| item["request"]["kind"] == "operation-contract")
        .expect("the explicit operation-contract request has a package result");
    assert_eq!(package_contract["record"], source_contract["record"]);
    assert_eq!(package.exit, source.exit);
}
