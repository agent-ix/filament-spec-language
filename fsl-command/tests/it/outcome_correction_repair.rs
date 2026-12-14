// SPDX-License-Identifier: AGPL-3.0-or-later
//! A repair consumes only predecessor data printed by the public lifecycle outcome.

use fsl_command::command::{self, RunRequest};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

const PROFILE: &str = "filament.temporal.timestamped-event.finite-window/v1";

fn request(level: u8) -> Value {
    json!({"format":"native-run/1", "request":{
        "models":[],
        "program":{"source":{"file":"seen.native","authority":"tests",
            "identity":"qsl4727:seen","document":"Seen","formal_revision":1}},
        "clocks":{"plant-ms":{"kind":"timestamped_event","timestamp_unit":"ms"}},
        "clause":{"selection":{"temporal":{"name":"Seen","trace":{"timestamped":{
            "observations":[
                {"position":{"sample":{"level":{"integer":"0"}}},"stamp":0},
                {"position":{"sample":{"level":{"integer":level.to_string()}}},"stamp":4}],
            "progress":{"watermark":7,"completeness":{"complete":{"through":7}},
                "scope":"closed","execution":"closed"},
            "lower_boundary":"authoritative-origin",
            "binding":{"profile":PROFILE,"clock":"plant-ms",
                "parameters":{"kind":"timestamped_event","timestamp_unit":"ms"}}
        }}}},"observations":{}}
    }})
}

fn write(directory: &Path, name: &str, request: &Value) -> std::path::PathBuf {
    let path = directory.join(name);
    std::fs::write(&path, serde_json::to_vec(request).unwrap()).unwrap();
    path
}

/// Serialize and read back exactly the typed outcome the Driver prints.
/// Deliberately never inspect RunResult.value, which is the private native view.
fn printed(directory: &Path, name: &str, request: &Value) -> (u8, Value) {
    let path = write(directory, name, request);
    let result = command::run(&RunRequest::new(&path, &crate::negotiation::Fr290))
        .expect("the timestamped request evaluates");
    let bytes = fsl_command::outcome_format::outcome_document_bytes(
        &result.outcome.expect("a public lifecycle outcome"),
    )
    .unwrap();
    (result.exit_code, serde_json::from_slice(&bytes).unwrap())
}

#[test]
#[trace("FR-985-AC-1", "FR-286-AC-46", "FR-526-AC-2")]
fn repair_is_admitted_from_only_printed_predecessor_values() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("seen.native"),
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile w = \"{PROFILE}\";\n\
         record Reading {{ level: Int[0,9]; }}\n\
         temporal Seen using w over (r: Reading) clock \"plant-ms\" on origin \
         {{ eventually[0,5] holds(r.level = 2) }}\n"
        ),
    )
    .unwrap();
    let (exit, original) = printed(directory.path(), "original.json", &request(0));
    assert_eq!(exit, 10, "{original}");
    assert_eq!(original["format"], "filament-outcome/1");
    for member in [
        "result_identity",
        "input_identity",
        "relation",
        "lineage",
        "evidence_ledger",
    ] {
        assert!(
            original.get(member).is_none(),
            "{member} belongs only to the clause item"
        );
    }
    let schema: Value = serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1).unwrap();
    let schema = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .unwrap();
    assert!(schema.is_valid(&original), "{original}");
    let predecessor = &original["items"][0];
    let identity = predecessor["result_identity"]
        .as_str()
        .expect("printed predecessor identity");
    let ledger = &predecessor["evidence_ledger"];
    assert_eq!(predecessor["relation"], "original");
    assert_eq!(predecessor["lineage"], 0);
    std::fs::write(
        directory.path().join("ledger.json"),
        serde_json::to_vec(ledger).unwrap(),
    )
    .unwrap();

    let mut repair = request(2);
    let selection = &mut repair["request"]["clause"]["selection"]["temporal"];
    selection["relation"] = json!({"superseding":identity});
    selection["evidence_ledger"] = json!("ledger.json");
    let (exit, repaired) = printed(directory.path(), "repair.json", &repair);
    assert_eq!(exit, 0, "{repaired}");
    assert!(schema.is_valid(&repaired), "{repaired}");
    let item = &repaired["items"][0];
    assert_eq!(item["result"], "tested");
    assert_eq!(item["relation"], json!({"superseding":identity}));
    assert_eq!(item["lineage"], 1);
    assert_ne!(item["result_identity"], predecessor["result_identity"]);
    assert_ne!(item["input_identity"], predecessor["input_identity"]);
    assert_eq!(original["items"][0]["lineage"], 0);

    repair["request"]["clause"]["selection"]["temporal"]["relation"] =
        json!({"superseding": "wrong-predecessor"});
    let path = write(directory.path(), "wrong.json", &repair);
    let refusal = command::run(&RunRequest::new(&path, &crate::negotiation::Fr290))
        .err()
        .expect("a wrong predecessor is refused");
    assert_eq!(refusal.category().exit_code(), 20);
    assert!(refusal
        .value()
        .unwrap()
        .to_string()
        .contains("predecessor-unknown"));
}
