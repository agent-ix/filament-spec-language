// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared, finite scalar limits for replay unit tests.

use filament_exact::ScalarLimits;
use filament_semantic_value::value_path::{InvocationDocumentRef, ObservationIdentity};

pub(crate) const fn scalar_limits() -> ScalarLimits {
    ScalarLimits {
        integer_bits: 65_536,
        decimal_digits: 65_536,
        scale_expansion: 65_536,
        text_input_bytes: 1_048_576,
        text_scalars: 1_048_576,
        normalized_scalars: 18_874_368,
        unit_edges: 65_536,
        value_occurrences: 1_000_000,
        work_units: 10_000_000,
        result_units: 10_000_000,
        projection_bytes: 67_108_864,
    }
}

/// The linked invocation and pre-snapshot documents required by function
/// replay fixtures that select an observed source value.
pub fn function_source_documents(
    invocation: &InvocationDocumentRef,
    observation: &ObservationIdentity,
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
        serde_json::to_vec(&invocation_document).expect("the invocation fixture serializes"),
        serde_json::to_vec(&snapshot_document).expect("the pre-snapshot fixture serializes"),
    ]
}
