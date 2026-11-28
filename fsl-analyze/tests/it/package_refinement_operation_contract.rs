// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: generated refinement operation-contract inputs on the package route.

#[path = "../../../tests/support/refinement_cas.rs"]
mod refinement_fixture;

use ix_trace_rs::trace;
use serde_json::{Value, json};

use crate::analyze_cli_support::{
    HANDOFF, Workspace, analyze, label, package_selection, request_members,
};

fn refinement_request(
    ws: &Workspace,
    refinement: &str,
) -> (
    crate::analyze_cli_support::Run,
    Value,
    Vec<u8>,
    refinement_fixture::World,
) {
    let variant = refinement_fixture::Variant::CAS;
    let world = refinement_fixture::World::with(variant, refinement);
    let domain_documents = refinement_fixture::documents(variant);
    let model_files: Vec<Value> = domain_documents
        .iter()
        .enumerate()
        .map(|(index, bytes)| {
            let file = format!("model-{index}.json");
            ws.write(&file, bytes);
            json!({"format": "semantic-ir/2.0.0", "source": {
                "file": file, "authority": "test", "identity": format!("cas-model-{index}"),
                "document": "Counter", "formal_revision": 1
            }})
        })
        .collect();
    let mut request = request_members(Some(json!([{
        "claim": "CasRefinesCounter",
        "kind": "operation-contract"
    }])));
    request["models"] = Value::Array(model_files);

    let snapshots: Vec<Value> = world
        .snapshot_provision()
        .values()
        .enumerate()
        .map(|(index, bytes)| {
            let file = format!("snapshot-{index}.json");
            ws.write(&file, bytes);
            json!({"file": file})
        })
        .collect();
    request["documents"] = Value::Array(snapshots);

    let program =
        refinement_fixture::unit_text(&refinement_fixture::packages(variant), refinement, variant);
    ws.write("program.fsl", program.as_bytes());
    let request_path = ws.write(
        "analyze.json",
        json!({"format": "native-analyze/1", "request": request})
            .to_string()
            .as_bytes(),
    );
    let source = analyze(&request_path);
    let request: Value =
        serde_json::from_slice(&std::fs::read(request_path).expect("request is written"))
            .expect("request JSON");
    let (members, package) = package_selection(ws, &request["request"]);
    (source, members, package, world)
}

fn generated_operation_contract_record_count(
    package: &fsl_package::CheckedPackage,
    refinement_node: &filament_exact::NodeKey,
) -> usize {
    use fsl_semantics::check::Capability;

    package
        .graph()
        .requirements()
        .iter()
        .filter(|(occurrence, record)| {
            occurrence.node() == refinement_node
                && occurrence.origin().role().as_str() == "generated"
                && record.requirements().kind() == Capability::OperationContract
        })
        .count()
}

fn operation_contract_nodes(wire: &Value) -> usize {
    wire["semantic_graph"]["nodes"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|node| node["node_tag"] == "claim" && node["semantic_form"] == "operation_contract")
        .count()
}

fn package_analyze(ws: &Workspace, members: &Value) -> crate::analyze_cli_support::Run {
    std::fs::remove_file(ws.path("program.fsl")).expect("source program is removed");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("retained sources are removed");
    analyze(
        &ws.write(
            "package-analyze.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    )
}

/// The name-plus-kind selector expands to the generated initial obligation
/// (ordinal 0) and one generated obligation per refinement step (ordinals
/// k+1). The source result is the reference behavior for the package route.
#[trace("FR-940-AC-54", "FSpec-FR-485-AC-14")]
#[test]
fn refinement_operation_contract_selection_matches_generated_source_occurrences() {
    let ws = Workspace::new("refinement-operation-contract-package");
    let refinement = refinement_fixture::cas_refines_counter();
    let (source, members, bytes, world) = refinement_request(&ws, &refinement);

    let refinement_node = world
        .refinement()
        .v2_emission()
        .expect("the refinement has a V2 package node")
        .identity;
    let mut generated: Vec<u64> = world
        .package()
        .graph()
        .requirements()
        .iter()
        .filter(|(occurrence, record)| {
            occurrence.node() == &refinement_node
                && occurrence.origin().role().as_str() == "generated"
                && record.requirements().kind()
                    == fsl_semantics::check::Capability::OperationContract
        })
        .map(|(occurrence, _)| occurrence.origin().ordinal())
        .collect();
    generated.sort_unstable();
    assert_eq!(
        generated.first(),
        Some(&0),
        "ordinal 0 is the initial occurrence"
    );
    assert_eq!(generated.get(1), Some(&1), "the first step has ordinal 1");
    assert!(
        generated
            .iter()
            .enumerate()
            .all(|(step, ordinal)| *ordinal == step as u64)
    );
    assert_eq!(
        generated_operation_contract_record_count(world.package(), &refinement_node),
        generated.len(),
        "the checked source graph exposes the generated initial and step records"
    );

    let wire: Value = serde_json::from_slice(&bytes).expect("emitted package JSON");
    assert_eq!(operation_contract_nodes(&wire), 0);
    assert!(
        wire["requirement_items"]
            .as_array()
            .expect("requirement rows")
            .iter()
            .all(|row| row["kind"] != "operation-contract")
    );

    let package = package_analyze(&ws, &members);
    assert_eq!(package.exit, source.exit);
    assert_eq!(
        package.document()["items"].as_array().map(Vec::len),
        Some(generated.len())
    );
    assert_eq!(package.stdout, source.stdout);
    for item in package.document()["items"]
        .as_array()
        .expect("settled items")
    {
        assert!(
            label(item) == "proved" || label(item) == "unsupported",
            "{item}"
        );
    }
}

/// An `any` step remains visible as an unsupported generated operation
/// contract on both routes and carries no checker verdict or counterexample.
#[trace("FR-940-AC-55", "FSpec-FR-485-AC-14")]
#[test]
fn any_refinement_operation_contract_is_unsupported_without_contract_reading() {
    let refinement = refinement_fixture::cas_refines_counter()
        .replace(
            "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitA -> any;",
        )
        .replace(
            "step Impl::Counter::commitB -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitB -> any;",
        );
    let ws = Workspace::new("refinement-any-operation-contract-package");
    let (source, members, _, _) = refinement_request(&ws, &refinement);
    let package = package_analyze(&ws, &members);
    for result in [source.document(), package.document()] {
        let items = result["items"].as_array().expect("generated items");
        assert!(!items.is_empty());
        for item in items {
            assert_eq!(label(item), "unsupported", "{item}");
            assert_eq!(
                item["record"]["diagnostic"]["detail"]["reason"], "no-contract-level-reading",
                "{item}"
            );
            assert!(item.get("check").is_none(), "no check ran: {item}");
            assert!(
                item.get("counterexample").is_none(),
                "no counterexample: {item}"
            );
        }
    }
}
