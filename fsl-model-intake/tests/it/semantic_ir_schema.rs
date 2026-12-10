// SPDX-License-Identifier: AGPL-3.0-or-later
//! Upstream semantic-IR schema refusals at the model-intake boundary.

use ix_trace_rs::trace;
use serde_json::json;

use crate::model_operations::{attempt_update_modifies_version_number, config_version_document};

fn document() -> Vec<u8> {
    config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    )
}

/// TC-565: the upstream semantic-IR schema rejects an unknown population
/// member before model intake receives the document.
#[trace("TC-565")]
#[test]
fn schema_refuses_an_unknown_population_member() {
    let mut envelope: serde_json::Value = serde_json::from_slice(&document()).expect("valid JSON");
    envelope["populations"][0]["unknown"] = json!(true);

    let bundle = json!({ "ir": envelope });
    let bundle = agent_ix_semantic_ir::json::parse(
        &serde_json::to_string(&bundle).expect("serialize schema input"),
    )
    .expect("the input bundle is JSON");
    let diagnostics = agent_ix_semantic_ir::schema::decide(&bundle);
    let refusal = diagnostics
        .iter()
        .find(|diagnostic| {
            diagnostic.pointer == "/ir/populations/0"
                && diagnostic.message == "the member unknown is not one this schema admits"
        })
        .expect("the semantic IR schema refuses an unknown population member");
    assert_eq!(refusal.code, agent_ix_semantic_ir::schema::SCHEMA_VIOLATION);
}
