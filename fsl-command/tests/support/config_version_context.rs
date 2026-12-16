// SPDX-License-Identifier: AGPL-3.0-or-later
//! The ConfigVersion invocation and snapshots extended with a machine context.

use serde_json::{json, Value};
use std::path::Path;

pub(crate) fn add_context_fixture(directory: &Path, unit_file: &str, package: &str) {
    let model_path = directory.join("spine-model.semantic-ir.json");
    let mut model: Value = serde_json::from_slice(&std::fs::read(&model_path).unwrap()).unwrap();
    let machine = format!("ix://{package}/OrderLifecycle");
    let origin = |node: &str| {
        json!({"generated": {
            "generatorIdentity": node,
            "generatorVersion": "1.0.0",
            "inputIdentities": [node],
        }})
    };
    let field = |name: &str| {
        let identity = format!("{machine}/{name}");
        json!({"identity": identity, "name": name,
            "typeRef": "ix://filament/native/Boolean", "presence": "required",
            "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": origin(&identity)})
    };
    let operation = |name: &str, modifies: &[&str]| {
        let identity = format!("{machine}/{name}");
        json!({"identity": identity, "name": name, "params": [], "pre": [], "post": [],
            "frame": {"modifies": modifies.iter().map(|field| format!("{machine}/{field}")).collect::<Vec<_>>(),
                "creates": [], "deletes": []}, "origin": origin(&identity)})
    };
    let state = |name: &str| {
        let identity = format!("{machine}/{name}");
        json!({"identity": identity, "name": name, "origin": origin(&identity)})
    };
    let transition = |name: &str, from: &str, to: &str, trigger: &str| {
        let identity = format!("{machine}/{name}");
        json!({"identity": identity, "from": format!("{machine}/{from}"),
            "to": format!("{machine}/{to}"), "trigger": format!("{machine}/{trigger}"),
            "emits": [], "origin": origin(&identity)})
    };
    let clause_identity = format!("{machine}/Consistent");
    let machine_type = json!({
        "identity": machine,
        "displayName": machine,
        "kind": {"module": package, "name": "state_machine"},
        "roles": [], "origin": origin(&machine), "constraints": [], "extensions": [],
        "unknownPolicy": "reject", "fields": [field("placed"), field("cancelled")],
        "operations": [operation("place", &["placed"]), operation("cancel", &["cancelled"])],
        "clauses": [{"identity": clause_identity, "language": "filament", "clauseId": "Consistent",
            "text": "not (self.placed and self.cancelled)", "origin": origin(&clause_identity)}],
        "states": [state("Draft"), state("Placed"), state("Cancelled")],
        "transitions": [transition("transition0", "Draft", "Placed", "place"),
            transition("transition1", "Draft", "Cancelled", "cancel"),
            transition("transition2", "Placed", "Cancelled", "cancel")],
    });
    model["types"].as_array_mut().unwrap().push(machine_type);
    let construct = model["constructs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["kind"]["name"] == "object_type")
        .unwrap()
        .clone();
    let mut lifecycle_construct = construct;
    lifecycle_construct["kind"]["name"] = json!("state_machine");
    lifecycle_construct["construct"]["meaning"] = json!("filament.meaning.model.state-machine/v1");
    lifecycle_construct["construct"]["members"] =
        json!({"states": "required", "transitions": "required"});
    model["constructs"]
        .as_array_mut()
        .unwrap()
        .push(lifecycle_construct);
    std::fs::write(&model_path, serde_json::to_vec(&model).unwrap()).unwrap();

    let unit_path = directory.join(unit_file);
    let mut unit = std::fs::read_to_string(&unit_path).unwrap();
    unit.push_str("invariant Consistent using v on Config::OrderLifecycle at current { not (self.placed and self.cancelled) }\n");
    std::fs::write(unit_path, unit).unwrap();

    let invocation_identity = "test:fr-652:invocation";
    let machine_fields = |placed, cancelled| json!({"placed": {"boolean": placed}, "cancelled": {"boolean": cancelled}});
    let pre_path = directory.join("spine-pre-snapshot.json");
    let post_path = directory.join("spine-post-snapshot.json");
    for (path, observation, placed, cancelled) in [
        (&pre_path, "pre", false, false),
        (&post_path, "post", true, false),
    ] {
        let mut snapshot: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        snapshot["invocation"] = json!({"authority": "agent-ix", "identity": invocation_identity});
        snapshot["observation"] = json!(observation);
        snapshot["contexts"] =
            json!([{"machine": machine, "fields": machine_fields(placed, cancelled)}]);
        std::fs::write(path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
    }
    let invocation_path = directory.join("spine-invocation.json");
    let mut invocation: Value =
        serde_json::from_slice(&std::fs::read(&invocation_path).unwrap()).unwrap();
    invocation["identity"] = json!({"authority": "agent-ix", "identity": invocation_identity});
    invocation["context"] = json!(machine);
    invocation["operation"] = json!("place");
    invocation["self"] = Value::Null;
    invocation["parameters"] = json!({});
    invocation["result"] = Value::Null;
    std::fs::write(invocation_path, serde_json::to_vec(&invocation).unwrap()).unwrap();
}
