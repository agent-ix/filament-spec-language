// SPDX-License-Identifier: AGPL-3.0-or-later
//! Full CLI parity for model frames with lifecycle operation owners.

use std::io::Write as _;
use std::path::Path;

use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{compile_config_version_with_model, from_source_then_package};
use crate::config_version_spine::cases::Case;
use crate::config_version_spine::spine;

#[path = "../../support/config_version_context.rs"]
mod config_version_context;

fn append_clause(directory: &Path, clause: &str) {
    let mut unit = std::fs::OpenOptions::new()
        .append(true)
        .open(directory.join("program.fsl"))
        .unwrap();
    writeln!(unit, "{clause}").unwrap();
}

fn edit_json(path: &Path, update: impl FnOnce(&mut Value)) {
    let mut document = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    update(&mut document);
    std::fs::write(path, serde_json::to_vec(&document).unwrap()).unwrap();
}

fn frame(directory: &Path, models: &Value, operation: &str, wanted_exit: u8) {
    let clause = json!({"selection": {"frame": {"operation": operation, "invocation": "call"}},
        "observations": {"call": "spine-invocation.json",
            "pre": "spine-pre-snapshot.json", "post": "spine-post-snapshot.json"}});
    let (source, package) = from_source_then_package(directory, models, json!({"clause": clause}));
    assert_eq!(source.0, wanted_exit, "{source:?}");
    assert_eq!(package, source, "{operation}");
    if wanted_exit == 20 {
        assert_eq!(package.1["disposition"]["stage"], "admit", "{package:?}");
        assert_eq!(
            package.1["disposition"]["refusal"]["cause"], "wrong-invocation",
            "{package:?}"
        );
    }
}

#[test]
#[trace("FR-1039-AC-19")]
fn package_frame_selects_the_state_machine_and_rejects_the_wrong_context() {
    for wrong_context in [false, true] {
        let directory = tempfile::tempdir().unwrap();
        let models = compile_config_version_with_model(directory.path(), Case::Unchanged, |_| {
            config_version_context::add_context_fixture(
                directory.path(),
                "program.fsl",
                spine::PACKAGE_IDENTITY,
            );
            append_clause(
                directory.path(),
                "pre FramePlace using v on Config::OrderLifecycle::place { true }",
            );
        });
        if wrong_context {
            edit_json(
                &directory.path().join("spine-invocation.json"),
                |invocation| {
                    invocation["context"] = json!("ix://example/config-version/ConfigVersion");
                },
            );
        }
        frame(
            directory.path(),
            &models,
            "Config::OrderLifecycle::place",
            if wrong_context { 20 } else { 0 },
        );
    }
}

#[test]
#[trace("FR-1039-AC-19")]
fn package_frame_selects_the_process_and_rejects_the_wrong_context() {
    const OWNER: &str = "ix://example/config-version/Flow";
    const POPULATION: &str = "ix://example/config-version/flows";
    let origin = |identity: &str| {
        json!({"generated": {
            "generatorIdentity": identity, "generatorVersion": "1.0.0", "inputIdentities": [identity]
        }})
    };
    for wrong_context in [false, true] {
        let directory = tempfile::tempdir().unwrap();
        let models = compile_config_version_with_model(directory.path(), Case::Unchanged, |path| {
            edit_json(path, |model| {
                let constructs = model["constructs"].as_array_mut().unwrap();
                let mut construct = constructs
                    .iter()
                    .find(|item| item["kind"]["name"] == "object_type")
                    .unwrap()
                    .clone();
                construct["kind"]["name"] = json!("process");
                construct["construct"]["meaning"] = json!("filament.meaning.model.process/v1");
                construct["construct"]["members"] =
                    json!({"identityFields": "required", "steps": "required"});
                constructs.push(construct);
                let field = format!("{OWNER}/flag");
                let operation = format!("{OWNER}/go");
                let step = format!("{OWNER}/receive");
                model["types"].as_array_mut().unwrap().push(json!({
                    "identity": OWNER, "displayName": OWNER,
                    "kind": {"module": "example/config-version", "name": "process"},
                    "roles": [], "origin": origin(OWNER), "constraints": [], "extensions": [], "unknownPolicy": "reject",
                    "identityFields": [field],
                    "fields": [{"identity": field, "name": "flag", "typeRef": "ix://filament/native/Boolean",
                        "presence": "required", "nullable": false, "defaultKind": "none",
                        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                        "origin": origin(&field)}],
                    "operations": [{"identity": operation, "name": "go", "params": [], "pre": [], "post": [],
                        "frame": {"modifies": [], "creates": [], "deletes": []}, "origin": origin(&operation)}],
                    "steps": [{"identity": step, "name": "receive", "stepKind": "command",
                        "consumes": [], "emits": [], "origin": origin(&step)}],
                }));
                let populations = model["populations"].as_array_mut().unwrap();
                let mut population = populations[0].clone();
                population["identity"] = json!(POPULATION);
                population["displayName"] = json!(POPULATION);
                population["members"] = json!([OWNER]);
                population["origin"] = origin(POPULATION);
                populations.push(population);
            });
            append_clause(
                directory.path(),
                "pre FrameGo using v on Config::Flow::go { true }",
            );
        });
        for name in ["spine-pre-snapshot.json", "spine-post-snapshot.json"] {
            edit_json(&directory.path().join(name), |snapshot| {
                let populations = snapshot["populations"].as_array_mut().unwrap();
                let mut population = populations[0].clone();
                population["population"] = json!(POPULATION);
                population["objects"] = json!([{"key": "flow", "type": OWNER,
                    "fields": {"flag": {"boolean": true}}}]);
                populations.push(population);
            });
        }
        edit_json(
            &directory.path().join("spine-invocation.json"),
            |invocation| {
                invocation["context"] = if wrong_context {
                    json!("ix://example/config-version/ConfigVersion")
                } else {
                    json!(OWNER)
                };
                invocation["operation"] = json!("go");
                invocation["self"] = json!({"population": POPULATION, "key": "flow"});
                invocation["result"] = Value::Null;
            },
        );
        frame(
            directory.path(),
            &models,
            "Config::Flow::go",
            if wrong_context { 20 } else { 0 },
        );
    }
}
