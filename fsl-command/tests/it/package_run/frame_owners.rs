// SPDX-License-Identifier: AGPL-3.0-or-later
//! CLI frame runs over the admitted lifecycle operation owners.

use std::io::Write as _;
use std::path::Path;

use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{compile_config_version_with_model, from_source_then_package, run};
use crate::config_version_spine::cases::Case;
use crate::config_version_spine::spine;

#[path = "frame_owners/alias_controls.rs"]
mod alias_controls;

#[path = "frame_owners/process_controls.rs"]
mod process_controls;

#[path = "../../support/config_version_context.rs"]
mod config_version_context;

fn append_clause(directory: &Path, clause: &str) {
    let mut unit = std::fs::OpenOptions::new()
        .append(true)
        .open(directory.join("program.fsl"))
        .unwrap();
    writeln!(unit, "{clause}").unwrap();
}

fn append_attempt(directory: &Path, operation: &str) {
    let path = directory.join("program.fsl");
    let unit = std::fs::read_to_string(&path).unwrap().replacen(
        "model Config = ",
        "profile p = \"filament.protocol.finite-global/v1\";\nmodel Config = ",
        1,
    );
    std::fs::write(path, unit).unwrap();
    append_clause(
        directory,
        &format!(
            "protocol FrameAnchor using p over (input: Config::ConfigVersion) on origin {{\n\
         role R on Config;\n\
         run sequence Main {{\n\
         attempt RunFrame by R on {operation} contracts [] as (tried: Boolean) {{ true }};\n\
         }}\n\
         finish End as (outcome: Boolean) {{ true }};\n\
         }}"
        ),
    );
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
        let models = compile_config_version_with_model(directory.path(), Case::Unchanged, |path| {
            config_version_context::add_context_fixture(
                directory.path(),
                "program.fsl",
                spine::PACKAGE_IDENTITY,
            );
            edit_json(path, |model| {
                let machine = model["types"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .find(|row| row["kind"]["name"] == "state_machine")
                    .unwrap();
                machine["clauses"] = json!([]);
            });
            let unit = directory.path().join("program.fsl");
            let source = std::fs::read_to_string(&unit).unwrap();
            let without_invariant = source
                .lines()
                .filter(|line| !line.starts_with("invariant Consistent"))
                .collect::<Vec<_>>()
                .join("\n");
            std::fs::write(&unit, format!("{without_invariant}\n")).unwrap();
            append_attempt(directory.path(), "Config::OrderLifecycle::place");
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
fn package_frame_names_the_unsupported_process_population() {
    const OWNER: &str = "ix://example/config-version/Flow";
    let origin = |identity: &str| {
        json!({"generated": {
            "generatorIdentity": identity, "generatorVersion": "1.0.0", "inputIdentities": [identity]
        }})
    };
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
        });
        append_clause(
            directory.path(),
            "pre FrameGo using v on Config::Flow::go { true }",
        );
    });
    std::fs::remove_file(directory.path().join("program.fsl")).unwrap();
    let operation = "Config::Flow::go";
    let (exit, refusal) = run(
        directory.path(),
        json!({
            "models": models, "package": {"directory": "handoff"},
            "clause": {"selection": {"frame": {"operation": operation, "invocation": "call"}},
                "observations": {"call": "spine-invocation.json"}}
        }),
    );
    assert_eq!(exit, 21, "{refusal}");
    assert_eq!(refusal["code"], "unknown_required_feature", "{refusal}");
    assert_eq!(refusal["cause"], "unsupported-feature", "{refusal}");
    assert_eq!(refusal["stage"], "request", "{refusal}");
    assert_eq!(
        refusal["details"]["path"], "/request/clause/selection",
        "{refusal}"
    );
    let message = refusal["message"].as_str().unwrap();
    assert!(message.contains(operation), "{message}");
    assert!(message.contains("frame-process-population"), "{message}");
}
