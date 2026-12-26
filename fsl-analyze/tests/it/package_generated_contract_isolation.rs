// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940-AC-55/56: generated operation-contract package items settle in
//! isolation, retaining siblings and typed owner-form refusals.

use fsl_semantics::check::capability_wire;
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc,
};

use fsl_analyze::analyze::{BackendTool, Engine};
use fsl_analyze::provider::{ExternalProvider, ProviderRequest, ProviderVerdict};
use fsl_foundation::BackendId;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, analyze_with_providers, label, package_selection, request_over, Workspace,
};
use crate::graph_world::{config_version, CONFIG_CONTRACT};
use crate::provider_test_support::answers;

const OPERATION_CONTRACT: &str = r#"abstraction A using v {
  type Config::ConfigVersion to "store::Version" { versionNumber to "number" means Int[0, 3]; };
  population Config::config_history to "store::history";
  operation Config::ConfigVersion::attemptUpdate to "store::update" receiver "self" ();
}
"#;

const STEP_RELATION: &str = r#"relation Det using t over
  (x: Config::ConfigVersion::attemptUpdate, y: Config::ConfigVersion::attemptUpdate)
  { pre(x.self.versionNumber) = pre(y.self.versionNumber)
    implies x.self.versionNumber = y.self.versionNumber }
"#;

fn program() -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.infinite-trace/v1\";\n\
         model Config = \"test/config\";\n\
         {CONFIG_CONTRACT}{OPERATION_CONTRACT}{STEP_RELATION}"
    )
}

fn snapshot() -> Vec<u8> {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "s0"},
        "observation": "current",
        "model": {"identity": "test/config"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{
            "population": "ix://test/config/config_history",
            "complete": true,
            "objects": [{
                "key": "a",
                "type": "ix://test/config/ConfigVersion",
                "fields": {"versionNumber": {"integer": "0"}}
            }]
        }]
    })
    .to_string()
    .into_bytes()
}

fn request(ws: &Workspace, items: Value) -> std::path::PathBuf {
    request_over(
        ws,
        &program(),
        &config_version().document(),
        &[snapshot()],
        json!({"items": items}),
    )
}

fn analyze_package(ws: &Workspace, name: &str, members: &Value) -> crate::analyze_cli_support::Run {
    analyze(
        &ws.write(
            name,
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    )
}

fn forget_source(ws: &Workspace) {
    std::fs::remove_file(ws.path("program.fsl")).expect("delete source program");
    std::fs::remove_dir_all(ws.path("handoff/sources")).expect("delete handoff sources");
}

fn has_operation_contract_node_for_claim(wire: &Value, claim: &Value) -> bool {
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic nodes");
    let owner_index = nodes
        .iter()
        .position(|node| node["node_id"] == claim["node"])
        .expect("claim identifies its emitted owner node");
    let role = claim["occurrence"]["role"]
        .as_str()
        .expect("claim occurrence role");
    let ordinal = claim["occurrence"]["ordinal"]
        .as_u64()
        .expect("claim occurrence ordinal")
        .to_string();
    nodes.iter().any(|node| {
        let path = node["node_id"]["path"].as_array();
        node["node_tag"] == "claim"
            && node["semantic_form"] == "operation_contract"
            && path.is_some_and(|path| {
                path.first() == Some(&json!("claim"))
                    && path.get(1) == Some(&json!("operation_contract"))
                    && path.get(2) == Some(&json!({"node": owner_index}))
                    && path.get(3) == Some(&json!(role))
                    && path.get(4) == Some(&json!(ordinal))
            })
    })
}

#[derive(Debug)]
struct CheckerCalls(Arc<AtomicUsize>);

impl ExternalProvider for CheckerCalls {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        Ok({
            self.0.fetch_add(1, Ordering::Relaxed);
            answers(
                request,
                std::iter::repeat_with(|| ProviderVerdict::Proved)
                    .take(request.items().len())
                    .collect::<Vec<_>>(),
            )
        })
    }
}

fn operation_contract_provider(calls: Arc<AtomicUsize>) -> Engine {
    use filament_checked::model::capability::Capability;
    use fsl_route::{Candidate, ManifestMembers, Mode, ProviderOrigin};

    let members = ManifestMembers {
        domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
        fairness_kinds: None,
        evidence_kinds: None,
        memory_models: None,
        reductions: None,
    };
    let descriptor = fsl_route::descriptor_from_manifest(
        Candidate::new(BackendId::new("fsl.test-contract")),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(
            Some(capability_wire(Capability::OperationContract)),
            Some(Mode::Unbounded.to_wire()),
        )],
        members,
    )
    .expect("provider descriptor is valid");
    Engine::external(
        descriptor,
        BackendTool::new("test-contract-provider", "1").expect("tool metadata is valid"),
        Box::new(CheckerCalls(calls)),
    )
    .expect("contract provider is registered")
}

#[trace("FR-940-AC-55", "FR-940-AC-56")]
#[test]
fn unsupported_generated_operation_contract_keeps_its_model_claim_sibling() {
    let ws = Workspace::new("generated-contract-sibling-isolation");
    let items = json!([
        {"claim": "Det", "kind": "temporal-satisfaction"},
        {"claim": "Det", "kind": "operation-contract", "backend": "contract-checker"}
    ]);
    let path = request(&ws, items);
    let source = analyze(&path);
    let source_items = source.document()["items"]
        .as_array()
        .cloned()
        .expect("source items");
    assert_eq!(source_items.len(), 2, "{}", source.document());
    let source_model = source_items
        .iter()
        .find(|item| item["request"]["kind"] == "temporal-satisfaction")
        .expect("source model-claim item");
    let source_contract = source_items
        .iter()
        .find(|item| item["request"]["kind"] == "operation-contract")
        .expect("source generated code-claim item");
    assert_eq!(label(source_model), "proved", "{}", source.document());
    assert_eq!(
        label(source_contract),
        "unsupported",
        "{}",
        source.document()
    );
    assert_eq!(
        source_contract["record"]["cause"]["refusal"],
        "no-implementation-engine",
        "{}",
        source.document()
    );

    let request_document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("source request remains readable"))
            .expect("native-analyze request is JSON");
    let (members, bytes) = package_selection(&ws, &request_document["request"]);
    let package_wire: Value = serde_json::from_slice(&bytes).expect("emitted checked package");
    let rows = package_wire["requirement_items"]
        .as_array()
        .expect("requirement rows");
    let relation_model_row = rows
        .iter()
        .find(|row| {
            row["kind"] == "temporal-satisfaction" && row["claim"]["node"]["path"] == json!(["Det"])
        })
        .expect("relation model claim row");
    let relation_claim = &relation_model_row["claim"];
    assert!(
        rows.iter()
            .all(|row| { row["kind"] != "operation-contract" || row["claim"] != *relation_claim }),
        "generated relation code claim has no FR-825 source row for its owner/occurrence: {package_wire}"
    );
    assert!(
        !has_operation_contract_node_for_claim(&package_wire, relation_claim),
        "generated relation code claim has no FR-825 record node for its owner/occurrence: {package_wire}"
    );

    forget_source(&ws);
    let package = analyze_package(&ws, "package.json", &members);
    let package_document = package.document();
    let package_items = package_document["items"].as_array().expect("package items");
    assert_eq!(package_items.len(), 2, "{}", package_document);
    let package_model = package_items
        .iter()
        .find(|item| item["request"]["kind"] == "temporal-satisfaction")
        .expect("package model-claim sibling");
    let package_contract = package_items
        .iter()
        .find(|item| item["request"]["kind"] == "operation-contract")
        .expect("package generated code-claim item");
    assert_eq!(label(package_model), "proved", "{package_document}");
    assert_eq!(package_model["record"], source_model["record"]);
    assert_eq!(label(package_contract), "unsupported", "{package_document}");
    assert_eq!(package_contract["record"], source_contract["record"]);
    assert_eq!(package.exit, source.exit, "{package_document}");
}

#[trace("FR-940-AC-56")]
#[test]
fn missing_relation_owner_fact_is_a_typed_refusal_before_contract_checker() {
    use fsl_package::{AnalysisView, BarePackage};

    let ws = Workspace::new("generated-contract-owner-refusal");
    let items = json!([{
        "claim": "Det",
        "kind": "operation-contract",
        "backend": "fsl.test-contract"
    }]);
    let path = request(&ws, items);
    let request_document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("source request"))
            .expect("request JSON");
    let (members, bytes) = package_selection(&ws, &request_document["request"]);
    let mut wire: Value = serde_json::from_slice(&bytes).expect("checked package JSON");
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array_mut()
        .expect("semantic graph nodes");
    let relation = nodes
        .iter()
        .position(|node| node["semantic_form"] == "step_relation")
        .expect("generated relation owner node");
    let body_members = nodes[relation]["body"]["members"]
        .as_array_mut()
        .expect("relation body members");
    assert_eq!(
        body_members.len(),
        5,
        "the emitted relation form has order evidence"
    );
    assert_eq!(body_members[4]["name"], "subject_declaration_order");
    body_members.pop();
    let malformed = serde_json::to_vec(&wire).expect("legacy package serializes");

    let model = config_version().document();
    let packages =
        fsl_model_intake::package_input([model.as_slice()], fixture_bounds(), fixture_storage())
            .expect("the selected model admits");
    let admitted = fsl_package::admit_checked_package(
        &malformed,
        &packages,
        fsl_package::V2ReadLimits::bounded(1 << 24),
    )
    .expect("legacy omission is admitted before typed form selection");
    let bare = BarePackage::new(&admitted);
    let form_refusal = bare
        .model_relation_form(
            &bare.claim_name("Det").expect("relation claim row"),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect_err("the missing owner fact gets a typed form refusal");
    assert!(matches!(
        form_refusal,
        fsl_package::ModelRelationFormRefusal::MissingSubjectDeclarationOrder { .. }
    ));

    ws.write("handoff/checked-package.json", &malformed);
    forget_source(&ws);
    let calls = Arc::new(AtomicUsize::new(0));
    let provider = operation_contract_provider(Arc::clone(&calls));
    let package = analyze_with_providers(
        &ws.write(
            "package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
        vec![provider],
    );
    let document = package.document();
    assert_eq!(
        calls.load(Ordering::Relaxed),
        0,
        "typed selection refusal precedes checker/provider: {document}"
    );
    assert_eq!(package_items_len(&document), 1, "{document}");
    let item = package.item(0);
    assert_eq!(label(&item), "unsupported", "{document}");
    let diagnostic = &item["record"]["diagnostic"];
    assert_eq!(diagnostic["code"], "unknown_required_feature", "{document}");
    assert_eq!(diagnostic["cause"], "unsupported-feature", "{document}");
    let detail = &diagnostic["detail"];
    assert_eq!(
        detail["reason"], "missing-subject-declaration-order",
        "{document}"
    );
    assert_eq!(detail["package"], "analyze-unit", "{document}");
    assert_eq!(detail["node"], detail["locus"], "{document}");
    assert_eq!(detail["node"]["path"], json!(["Det"]), "{document}");
    assert!(
        !item["record"].get("counterexample").is_some(),
        "{document}"
    );
}

fn package_items_len(document: &Value) -> usize {
    document["items"].as_array().map_or(0, Vec::len)
}
