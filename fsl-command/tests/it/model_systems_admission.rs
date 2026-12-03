// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public native-run admission of systems model interface bindings.

use fsl_command::command;
use fsl_replay::Operation;
use ix_trace_rs::trace;
use std::path::PathBuf;

#[trace("FR-086-AC-5", "FSpec-FR-152-AC-4")]
#[test]
#[ignore = "requires the retained valid/invalid native-run reproducer directory"]
fn systems_interface_public_native_run() {
    let directory = PathBuf::from(
        std::env::var_os("QSL4098_REPRO_ROOT")
            .expect("QSL4098_REPRO_ROOT names the retained read-only reproducer"),
    );
    let mut outcomes = Vec::new();
    for request in [
        "type-029-positive-request.json",
        "type-029-refusal-request.json",
    ] {
        let (exit, document) =
            match command::run(&directory.join(request), &crate::negotiation::Fr290) {
                Ok(result) => (
                    result.exit_code,
                    serde_json::to_value(&result.value).expect("native result"),
                ),
                Err(error) => {
                    let document = serde_json::to_value(error.outcome_document(Operation::Execute))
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
    assert_eq!(valid["result"]["kind"], "completed");
    assert_eq!(valid["result"]["value"]["value"], true);
    let (invalid_exit, invalid) = &outcomes[1];
    assert_eq!(
        *invalid_exit, 20,
        "wrong Interface binding must refuse: {invalid}"
    );
    let diagnostics = invalid["diagnostics"].as_array().expect("diagnostics");
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic["code"] == "invalid_model_binding" && diagnostic["cause"] == "wrong-export"
        }),
        "wrong Interface binding must retain its typed cause: {invalid}"
    );
}
