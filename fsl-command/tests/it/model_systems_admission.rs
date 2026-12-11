// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public native-run admission of systems model interface bindings.

use fsl_command::command;
use fsl_replay::Operation;
use ix_trace_rs::trace;
use serde_json::json;

#[trace("FR-086-AC-5", "FR-086-AC-6", "FSpec-FR-152-AC-4")]
#[test]
fn systems_interface_public_native_run() {
    let directory = tempfile::tempdir().expect("native-run inputs");
    for (name, contents) in [
        (
            "type-029-positive-request.json",
            include_str!("../fixtures/systems-interface/type-029-positive-request.json"),
        ),
        (
            "type-029-positive.native",
            include_str!("../fixtures/systems-interface/type-029-positive.native"),
        ),
        (
            "type-029-refusal-request.json",
            include_str!("../fixtures/systems-interface/type-029-refusal-request.json"),
        ),
        (
            "type-029-refusal.native",
            include_str!("../fixtures/systems-interface/type-029-refusal.native"),
        ),
        (
            "type-029-refusal-model.native",
            include_str!("../fixtures/systems-interface/type-029-refusal-model.native"),
        ),
        (
            "type-topology.native",
            include_str!("../fixtures/systems-interface/type-topology.native"),
        ),
        (
            "type-029-systems.json",
            include_str!("../fixtures/systems-interface/type-029-systems.json"),
        ),
    ] {
        std::fs::write(directory.path().join(name), contents).expect("write retained input bytes");
    }
    let mut outcomes = Vec::new();
    for request in [
        "type-029-positive-request.json",
        "type-029-refusal-request.json",
    ] {
        let (exit, document) = match command::run(&fsl_command::command::RunRequest::new(
            &directory.path().join(request),
            &crate::negotiation::Fr290,
        )) {
            Ok(result) => (
                result.exit_code,
                serde_json::to_value(&result.value).expect("native result"),
            ),
            Err(error) => {
                let document: serde_json::Value = serde_json::from_slice(
                    &fsl_command::outcome_format::outcome_document_bytes(
                        &error.outcome_document(Operation::Execute),
                    )
                    .expect("typed refusal outcome writes"),
                )
                .expect("typed refusal outcome");
                (error.category().exit_code(), document)
            }
        };
        println!(
            "{request}: exit={exit} {}",
            serde_json::to_string(&document).expect("outcome JSON")
        );
        outcomes.push((exit, document));
    }
    let (valid_exit, valid) = &outcomes[0];
    assert_eq!(*valid_exit, 0, "valid control: {valid}");
    assert_eq!(valid["format"], "spine-run-result/1");
    assert_eq!(valid["outcome"]["kind"], "completed");
    assert_eq!(valid["outcome"]["value"]["value"], true);
    let (invalid_exit, invalid) = &outcomes[1];
    assert_eq!(
        *invalid_exit, 20,
        "wrong Interface binding must refuse: {invalid}"
    );
    let diagnostics = invalid["diagnostics"].as_array().expect("diagnostics");
    assert_eq!(
        diagnostics.len(),
        2,
        "both Port and Connection cascades: {invalid}"
    );
    let program = include_str!("../fixtures/systems-interface/type-029-refusal.native");
    let declaration = "model M = \"conformance/topology\";";
    let start = program
        .find(declaration)
        .expect("selecting model declaration");
    for diagnostic in diagnostics {
        assert_eq!(diagnostic["code"], "invalid_model_binding");
        assert_eq!(diagnostic["cause"], "wrong-export");
        assert_eq!(diagnostic["locus"]["kind"], "region");
        assert_eq!(
            diagnostic["locus"]["source"]["identity"],
            "inputs/type-029-refusal.native"
        );
        assert_eq!(diagnostic["locus"]["start"], json!(start));
        assert_eq!(diagnostic["locus"]["end"], json!(start + declaration.len()));
    }
    assert!(diagnostics[0]["message"]
        .as_str()
        .expect("Port refusal")
        .contains("required kind Interface"));
    assert!(diagnostics[1]["message"]
        .as_str()
        .expect("Connection refusal")
        .contains("required kind Port"));
}
