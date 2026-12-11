// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures and finite scalar limits shared by the replay unit tests. It names
//! only rank-0 items (ADR-039).

use filament_exact::ScalarLimits;
use filament_semantic_value::value_path::{InvocationDocumentRef, ObservationIdentity};

/// Read the independent checker decisions for one abstract fairness class.
///
/// This surface exists only for tests comparing the checker and producer
/// implementations; production callers must use the checker internally.
#[doc(hidden)]
pub fn abstract_class_decisions(
    class: &crate::refinement_data::AbstractClassData,
    transition: &filament_semantic_value::model_transition::ModelTransition,
    enabled: &[filament_semantic_value::model_transition::ModelTransition],
    taken: &crate::Taken,
    path: &[fsl_eval::simulation::protocol::ProtocolTransition],
) -> (bool, bool, bool, bool) {
    (
        crate::refinement::abstract_class_covers(class, transition),
        crate::refinement::abstract_class_is_enabled_in(class, enabled),
        crate::refinement::abstract_class_is_taken_by(class, taken),
        crate::refinement::abstract_class_is_taken_along(class, path),
    )
}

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

/// A structural node identity for a test fixture, distinct per `fill`.
#[cfg(test)]
pub(crate) fn fixture_node(fill: u8) -> filament_exact::NodeKey {
    filament_exact::NodeKey::new(
        "fixture",
        vec![filament_exact::PathSegment::Text(fill.to_string())],
        0,
    )
    .expect("a fixture node is admissible")
}

/// A parameter node's transcript name.
#[cfg(test)]
pub(crate) fn pn(node: &filament_exact::NodeKey) -> String {
    crate::witness_entry_name::witness_entry_name(node).expect("a node spells")
}

/// The admitted node identity of a checked node reference.
#[cfg(test)]
pub(crate) fn adm(reference: &fsl_semantics::check::NodeRef) -> filament_exact::NodeKey {
    reference
        .admitted()
        .expect("a checked reference is admitted")
        .clone()
}

/// A universe identity for a test fixture, distinct per `fill`.
#[cfg(test)]
pub(crate) fn fixture_universe(fill: u8) -> filament_exact::UniverseId {
    filament_exact::UniverseId::new(fixture_node(fill))
}

/// An effective declaration identity for a test fixture, distinct per `fill`.
#[cfg(test)]
pub(crate) fn fixture_effective(fill: u8) -> filament_exact::EffectiveId {
    filament_exact::EffectiveId::new(
        None,
        filament_exact::OriginalDeclarationKey::new("fixture", format!("node{fill}")),
    )
}

/// The invocation document reference of a function replay fixture.
#[cfg(test)]
pub(crate) fn test_invocation_ref() -> InvocationDocumentRef {
    InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "test-revision-1".to_owned(),
    }
}

/// A closed recording result entry with one compensation row.
#[cfg(test)]
pub(crate) fn recording_result_entry() -> serde_json::Value {
    use serde_json::json;
    json!({
        "recording":{"authority":"test","identity":"recording"},
        "closure":{"state":"closed","producer":"recording","premises":[]},
        "global":{"label":"refuted","basis":"recording","complete":false},
        "obligations":[{
            "obligation":{"kind":"compensation","node":"P::Effect"},
            "verdict":"violated","cause":"missing","basis":"observed",
            "witness":[0,1,2,3],
            "attempt_outcomes":[{"observation":1,"outcome":"failed"},{"observation":3,"outcome":"successful"}]
        }],
        "instance_recovery":[{"instance":{"authority":"runtime","kind":"workflow-instance","identity":[0,255,128]},"outcome":"pending"}],
        "unrelated_extension":{"open":true}
    })
}

/// Assert that the entry reader refuses `entry` with `cause` at `pointer`.
#[cfg(test)]
pub(crate) fn recording_result_refusal(
    entry: &serde_json::Value,
    cause: crate::outcome::RecordingResultCause,
    pointer: &str,
) {
    use crate::outcome::{read_recording_result_entry, OutcomeReadError};
    match read_recording_result_entry(entry).expect_err("mutated recording result must refuse") {
        OutcomeReadError::Recording {
            cause: actual,
            pointer: actual_pointer,
            ..
        } => {
            assert_eq!(actual, cause);
            assert_eq!(actual_pointer, pointer);
        }
        error => panic!("expected typed recording contract error, got {error}"),
    }
}
