// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public source/handoff controls for the populated Flow process.

use std::path::Path;

use filament_contract_model::{
    CheckedNodeKind, CheckedNodeOwner, ModelForm, RequirementExtent, RequirementRecord,
};
use fsl_package::V2ReadLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{append_attempt, append_clause, compile_config_version_with_model, edit_json};
use super::{from_source_then_package, run, Case};

const MODEL: &str = "example/config-version";
const OWNER: &str = "ix://example/config-version/Flow";
const POPULATION: &str = "ix://example/config-version/flows";
const OPERATION: &str = "Config::Flow::go";
const MAXIMUM: u64 = 3;

#[derive(Clone, Copy, Debug)]
enum FlowCase {
    AttemptOnly,
    ContractsPass,
    ReceiverReference,
    ContractViolation,
    FrameViolation,
    WrongContext,
    MissingReceiver,
}

fn origin(identity: &str) -> Value {
    json!({"generated": {
        "generatorIdentity": identity, "generatorVersion": "1.0.0", "inputIdentities": [identity]
    }})
}

fn install_flow(model: &mut Value, case: Option<FlowCase>) {
    let constructs = model["constructs"].as_array_mut().unwrap();
    let mut construct = constructs
        .iter()
        .find(|item| item["kind"]["name"] == "object_type")
        .unwrap()
        .clone();
    construct["kind"]["name"] = json!("process");
    construct["construct"]["meaning"] = json!("filament.meaning.model.process/v1");
    construct["construct"]["members"] = json!({"identityFields": "required", "steps": "required"});
    constructs.push(construct);

    let field = |name| {
        let identity = format!("{OWNER}/{name}");
        json!({"identity": identity, "name": name, "typeRef": "ix://filament/native/Boolean",
            "presence": "required", "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": origin(&identity)})
    };
    let operation = format!("{OWNER}/go");
    let step = format!("{OWNER}/receive");
    let mut clauses = Vec::new();
    let (requires, ensures): (&[&str], &[&str]) = match case {
        None => (&["true", "true"], &["true", "true"]),
        // Include a Boolean connective so the control demonstrates that the
        // caller actually evaluated the clause.
        Some(FlowCase::ContractsPass) => (&["not false", "not false"], &["not false", "not false"]),
        Some(FlowCase::ReceiverReference) => (&["not (self = self)"], &[]),
        Some(FlowCase::ContractViolation) => {
            (&["not false", "not true"], &["not true", "not false"])
        }
        _ => (&[], &[]),
    };
    let mut names = |kind, bodies: &[&str]| -> Vec<String> {
        bodies
            .iter()
            .enumerate()
            .map(|(position, body)| {
                let name = format!("{kind}{position}");
                let identity = format!("{OWNER}/{name}");
                clauses.push(json!({"identity": identity, "clauseId": name,
                "language": "filament", "text": body, "origin": origin(&identity)}));
                name
            })
            .collect()
    };
    let (requires, ensures) = (names("pre", requires), names("post", ensures));
    model["types"].as_array_mut().unwrap().push(json!({
        "identity": OWNER, "displayName": "Flow",
        "kind": {"module": MODEL, "name": "process"},
        "roles": [], "origin": origin(OWNER), "constraints": [], "extensions": [], "unknownPolicy": "reject",
        "identityFields": [format!("{OWNER}/flag")],
        "fields": [field("flag"), field("running")],
        "operations": [{"identity": operation, "name": "go", "params": [], "pre": requires, "post": ensures,
            "frame": {"modifies": [], "creates": [], "deletes": []}, "origin": origin(&operation)}],
        "clauses": clauses,
        "steps": [{"identity": step, "name": "receive", "stepKind": "command",
            "consumes": [], "emits": [], "origin": origin(&step)}],
    }));
    if case.is_some() {
        let populations = model["populations"].as_array_mut().unwrap();
        let mut population = populations[0].clone();
        population["identity"] = json!(POPULATION);
        population["displayName"] = json!("Flows");
        population["members"] = json!([OWNER]);
        population["origin"] = origin(POPULATION);
        populations.push(population);
    }
}

fn compile_flow(dir: &Path, case: Option<FlowCase>) -> Value {
    compile_config_version_with_model(dir, Case::Unchanged, |path| {
        edit_json(path, |document| install_flow(document, case));
        if case.is_some() {
            append_clause(
                dir,
                &format!("bound FlowCount on Config::flows [{MAXIMUM}]"),
            );
        }
        if matches!(case, Some(FlowCase::AttemptOnly)) {
            append_attempt(dir, OPERATION);
        } else {
            // The named clauses require the inventory to read self: Reference<Flow>.
            append_clause(dir, "pre FrameGo using v on Config::Flow::go { true }");
            append_clause(dir, "post AfterGo using v on Config::Flow::go { true }");
        }
    })
}

fn observations(dir: &Path, case: FlowCase) {
    for (name, post) in [
        ("spine-pre-snapshot.json", false),
        ("spine-post-snapshot.json", true),
    ] {
        edit_json(&dir.join(name), |snapshot| {
            let objects = if !post && matches!(case, FlowCase::MissingReceiver) {
                json!([])
            } else {
                let running = !(post && matches!(case, FlowCase::FrameViolation));
                json!([{"key": "flow", "type": OWNER,
                    "fields": {"flag": {"boolean": true}, "running": {"boolean": running}}}])
            };
            snapshot["populations"].as_array_mut().unwrap().push(json!({
                "population": POPULATION, "complete": true, "objects": objects,
            }));
        });
    }
    edit_json(&dir.join("spine-invocation.json"), |invocation| {
        invocation["context"] = if matches!(case, FlowCase::WrongContext) {
            json!("ix://example/config-version/ConfigVersion")
        } else {
            json!(OWNER)
        };
        invocation["operation"] = json!("go");
        invocation["self"] = json!({"population": POPULATION, "key": "flow"});
        invocation["result"] = Value::Null;
    });
}

fn admit_flow(
    dir: &Path,
) -> (
    filament_contract_model::CheckedPackageV2,
    fsl_semantics::model::intake::ModelPackageInput,
) {
    let bytes = std::fs::read(dir.join("handoff/checked-package.json")).unwrap();
    let model = std::fs::read(dir.join("spine-model.semantic-ir.json")).unwrap();
    let documents = crate::fixture_package_input([model.as_slice()]).unwrap();
    let limits = V2ReadLimits::fixture();
    let package = fsl_package::admit_checked_package(&bytes, &documents, limits)
        .expect("strict package admission retains the process population");
    (package, documents)
}

fn assert_population_record(dir: &Path) {
    let (package, _) = admit_flow(dir);
    let process = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            matches!(&node.owner, Some(CheckedNodeOwner::Model {identity, node})
            if identity.as_ref() == MODEL && node.as_ref() == OWNER)
        })
        .expect("canonical process node");
    assert_eq!(
        package.node_kind(&process.node_id),
        Some(CheckedNodeKind::Model(ModelForm::Process))
    );
    let mut matched = false;
    for row in package.requirement_items() {
        let Some(RequirementRecord::OperationContract(record)) = &row.record else {
            continue;
        };
        for population in &record.populations {
            if population.member_type != process.node_id {
                continue;
            }
            matched = true;
            // ConfigVersion's config_history sorts before flows in the same model.
            assert_eq!(population.ordinal, 1);
            assert_eq!(population.maximum, Some(MAXIMUM));
            assert!(record.model_objects.is_empty());
            assert_eq!(row.extent, RequirementExtent::Bounded);
        }
    }
    assert!(
        matched,
        "the operation contract must retain the Flow population"
    );
}

fn selection(operation: &str) -> Value {
    json!({"selection": {"frame": {"operation": operation, "invocation": "call"}},
        "observations": {"call": "spine-invocation.json",
            "pre": "spine-pre-snapshot.json", "post": "spine-post-snapshot.json"}})
}

#[test]
#[trace("FR-1039-AC-19")]
fn an_object_frame_prepares_authored_and_imported_process_clauses() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    let models = compile_flow(dir, None);
    let (source, package) = from_source_then_package(
        dir,
        &models,
        json!({"clause": selection("Config::ConfigVersion::attemptUpdate")}),
    );
    assert_eq!(source.0, 0, "{source:?}");
    assert_eq!(package, source);
}

#[test]
#[trace("FR-104-AC-5", "FSpec-FR-208-AC-9")]
fn a_populated_process_has_an_exact_admitted_operation_population() {
    let directory = tempfile::tempdir().unwrap();
    compile_flow(directory.path(), Some(FlowCase::AttemptOnly));
    assert_population_record(directory.path());
}

#[test]
#[trace("FR-1039-AC-19")]
fn pre_cancelled_package_process_run_preserves_the_typed_stop() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    let models = compile_flow(dir, Some(FlowCase::AttemptOnly));
    let path = dir.join("cancelled.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format":"native-run/1", "request":{
            "models":models,
            "package":{"directory":"handoff"},
            "clause":selection(OPERATION)
        }}))
        .unwrap(),
    )
    .unwrap();
    let fixture = fsl_replay_base::test_support::prelude::FixtureContext::new().with_deadline();
    let mut request = fsl_command::command::RunRequest {
        cancel: Some(fixture.bounds().cancel()),
        ..fsl_command::command::RunRequest::new(&path, crate::negotiation::fr290())
    };
    let Err(error) = fsl_command::command::run(&mut request) else {
        panic!("pre-cancellation must stop package preparation");
    };
    let outcome = error.value().unwrap();
    assert_eq!(error.category().exit_code(), 22);
    assert_eq!(outcome["code"], "cancelled");
    assert_eq!(outcome["cause"], "deadline");
}

#[test]
#[trace(
    "FR-1039-AC-19",
    "FR-104-AC-5",
    "FSpec-FR-208-AC-9",
    "FR-702-AC-1",
    "FR-702-AC-2"
)]
fn populated_process_frames_return_the_same_complete_result_and_exit() {
    for (case, exit) in [
        (FlowCase::AttemptOnly, 0),
        (FlowCase::ContractsPass, 0),
        (FlowCase::ContractViolation, 10),
        (FlowCase::FrameViolation, 10),
        (FlowCase::WrongContext, 20),
        (FlowCase::MissingReceiver, 20),
        (FlowCase::ReceiverReference, 10),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let dir = directory.path();
        let models = compile_flow(dir, Some(case));
        observations(dir, case);
        let clause = selection(OPERATION);
        let (source, package) = from_source_then_package(dir, &models, json!({"clause": clause}));
        assert_eq!(source.0, exit, "{case:?}: {source:?}");
        assert_eq!(package, source, "{case:?}");
        let disposition = &package.1["disposition"];
        match case {
            FlowCase::AttemptOnly => {
                let (exit, result) = run(
                    dir,
                    json!({"models": models, "clause": clause,
                    "package": {"file": "package.json", "equality": "handoff/equality.json"}}),
                );
                assert_eq!(exit, 21, "{result}");
                let message = result["message"].as_str().unwrap();
                assert!(
                    message.contains("frame-model-alias") && message.contains(OPERATION),
                    "{message}"
                );
            }
            FlowCase::ContractsPass => {}
            FlowCase::ReceiverReference => {
                let contract = &disposition["operation_contract"];
                assert_eq!(contract["operation"]["node"], format!("{OWNER}/go"));
                assert_eq!(contract["position"], 0);
                assert_eq!(contract["member"], "Operation.pre[0]");
            }
            FlowCase::ContractViolation => {
                let contract = &disposition["operation_contract"];
                assert_eq!(contract["operation"]["node"], format!("{OWNER}/go"));
                assert_eq!(contract["position"], 1);
                assert_eq!(contract["member"], "Operation.pre[1]");
            }
            FlowCase::FrameViolation => {
                let witness = &disposition["refusal"]["frame_witness"];
                assert_eq!(witness["cause"], "unauthorized-change");
                assert_eq!(witness["population"], POPULATION);
                assert_eq!(witness["change"]["field"], "running");
                assert_eq!(witness["change"]["object"], "flow");
            }
            FlowCase::WrongContext | FlowCase::MissingReceiver => {
                assert_eq!(disposition["stage"], "admit");
                let cause = if matches!(case, FlowCase::WrongContext) {
                    "wrong-invocation"
                } else {
                    "wrong-role-mapping"
                };
                assert_eq!(disposition["refusal"]["cause"], cause);
            }
        }
    }
}
