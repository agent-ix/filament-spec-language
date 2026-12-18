// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model packages retain admission for their selected rule manifest.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, package_selection, request_over, Workspace, HANDOFF};
use crate::graph_world::config_version;

fn snapshot() -> Vec<u8> {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "start"},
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

fn package_run(ws: &Workspace, members: &Value) -> crate::analyze_cli_support::Run {
    analyze(
        &ws.write(
            "package-analyze.json",
            json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": members})
                .to_string()
                .as_bytes(),
        ),
    )
}

/// FR-110-AC-7: the generated model rule-manifest selection is admitted as
/// a built-in model selection, preserving an ordinary model item's result.
#[trace("FR-110-AC-7")]
#[test]
fn an_ordinary_model_rule_manifest_is_admitted_for_source_package_parity() {
    let ws = Workspace::new("ordinary-model-rule-manifest-admission");
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        profile m = \"filament.model.complete/v1\";\n\
        model Config = \"test/config\";\n\
        invariant Nonnegative using v on Config::ConfigVersion at current { self.versionNumber >= 0 }\n";
    let source_path = request_over(
        &ws,
        unit,
        &config_version().document(),
        &[snapshot()],
        json!({"items": [{"claim": "Nonnegative"}]}),
    );
    let source = analyze(&source_path);
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(source.item(0)["record"]["backend"], "en-1");

    let request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request is written"))
            .expect("source request is JSON");
    let (members, bytes) = package_selection(&ws, &request["request"]);
    let manifest_identity = "filament.model.complete.rules/v1";
    let package_json = bytes_value(&bytes);
    let selections = package_json["lock"]["definition_selections"]
        .as_array()
        .expect("emitted lock selections");
    assert!(
        selections.iter().any(|selection| {
            selection["authority"] == "agent-ix" && selection["identity"] == manifest_identity
        }),
        "the model package selects its rule manifest"
    );
    let compiled =
        fsl_command::checked_handoff::compile(&ws.path(HANDOFF)).expect("source handoff compiles");
    fsl_package::admit_checked_package(
        &bytes,
        compiled.packages(),
        fsl_package::V2ReadLimits::bounded(1 << 24),
    )
    .expect("the emitted ordinary model package is admitted");

    let package = package_run(&ws, &members);
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(package.item(0)["record"], source.item(0)["record"]);
}

fn bytes_value(bytes: &[u8]) -> Value {
    serde_json::from_slice(bytes).expect("checked package is JSON")
}
