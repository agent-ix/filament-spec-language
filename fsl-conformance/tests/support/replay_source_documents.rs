// SPDX-License-Identifier: AGPL-3.0-or-later
//! Linked invocation and pre-snapshot documents for function replay fixtures.

/// Build the source documents selected by a replay-context call.
pub(crate) fn function_source_documents(
    invocation: &fsl_qualification::conformance_support::fsl_replay::InvocationDocumentRef,
    observation: &fsl_qualification::conformance_support::filament_semantic_value::value_path::ObservationIdentity,
) -> Vec<Vec<u8>> {
    let invocation_document = serde_json::json!({
        "format": "filament.state.invocation/v1",
        "identity": {
            "authority": invocation.authority,
            "identity": invocation.identity,
            "revision_namespace": invocation.revision_namespace,
            "revision": invocation.revision,
        },
        "context": "ix://test/fixture/Context",
        "operation": "run",
        "self": {"population": "ix://test/fixture/items", "key": "item"},
        "pre": {"identity": {
            "authority": observation.authority,
            "identity": observation.identity,
        }},
        "post": {"identity": {
            "authority": observation.authority,
            "identity": "ix://test/post-snapshot",
        }},
        "parameters": {},
        "result": null,
        "created": [],
        "deleted": [],
    });
    let snapshot_document = serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {
            "authority": observation.authority,
            "identity": observation.identity,
        },
        "observation": "pre",
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [],
    });

    vec![
        serde_json::to_vec(&invocation_document).expect("invocation document serializes"),
        serde_json::to_vec(&snapshot_document).expect("pre-snapshot document serializes"),
    ]
}
