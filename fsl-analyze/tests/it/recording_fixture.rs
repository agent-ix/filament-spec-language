// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical wire envelope shared by analyzer recording fixtures.

use filament_checked::key::DeclarationKey;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::SubjectSystem;
use fsl_replay::{RuntimeValuePath, ValuePathSubject};
use serde_json::{json, Value};

pub(crate) fn workflow_instance() -> Value {
    json!({"authority":"runtime-B", "kind":"workflow-instance", "identity":[0,255,128]})
}

pub(crate) fn recording_identity() -> Value {
    json!({"authority":"test", "identity":"recording"})
}

/// Complete a positive recording fixture's origin selection and lifecycle
/// evidence. Malformed and missing-field regression cases should construct
/// their wire values directly instead. The evidence map is explicit so a
/// fixture cannot manufacture a trigger or recovery checkpoint from an
/// observation's other fields.
pub(crate) fn complete_origin_document(
    mut recording: Value,
    execution_instance: Value,
    evidence: &[(usize, Value)],
) -> Value {
    if recording.get("execution_instance").is_none() {
        recording["execution_instance"] = execution_instance.clone();
    }
    let selected_instance = recording["execution_instance"].clone();
    let observations = recording["observations"]
        .as_array_mut()
        .expect("recording observations are an array");
    for (index, observation) in observations.iter_mut().enumerate() {
        match observation["kind"].as_str() {
            Some("activate" | "recovery") => {
                let (_, value) = evidence
                    .iter()
                    .find(|(evidence_index, _)| *evidence_index == index)
                    .unwrap_or_else(|| {
                        panic!("lifecycle observation {index} needs typed evidence")
                    });
                observation["evidence"] = value.clone();
            }
            _ => assert!(
                !evidence
                    .iter()
                    .any(|(evidence_index, _)| *evidence_index == index),
                "only activation and recovery observations carry lifecycle evidence"
            ),
        }
        match observation.get("instance") {
            None | Some(Value::Null) => {
                observation["instance"] = selected_instance.clone();
            }
            Some(Value::String("w-1")) => {
                observation["instance"] = selected_instance.clone();
            }
            Some(_) => {}
        }
    }
    recording
}

/// Supply the required recording selection and caller root without replacing
/// protocol-specific fields or a test's deliberate malformed value.
pub(crate) fn complete_item(
    mut item: Value,
    assessed_root: Value,
    execution_instance: Value,
) -> Value {
    if item["kind"] == "global-conformance" && item.get("recording").is_some() {
        if item.get("execution_instance").is_none() {
            item["execution_instance"] = execution_instance;
        }
        if item.get("assessed_root").is_none() {
            item["assessed_root"] = assessed_root;
        }
    }
    item
}

/// Build the exact object-root wire value from the original selected model.
pub(crate) fn caller_root(
    system: &ModelSystem<'_>,
    object_type: &DeclarationKey,
    instance: &ModelInstance,
) -> Value {
    let declared = system
        .reference_model()
        .type_identity(object_type)
        .expect("fixture's checked model declares the selected type");
    let object = system
        .written_reference(declared, instance)
        .expect("fixture's model admits the selected object");
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 10_000_000,
            output_bytes: 16_777_216,
        },
    );
    let mut root = fsl_replay::runtime_value_path_json(
        &RuntimeValuePath {
            observation: fsl_replay::ObservationIdentity {
                authority: "test".to_owned(),
                identity: "selected-origin-claim".to_owned(),
            },
            subject: ValuePathSubject::Object(object),
            steps: Vec::new(),
        },
        Some(&mut output_owner),
    )
    .expect("the object root has an admitted wire representation");
    root.as_object_mut()
        .expect("the root writer emits an object")
        .remove("root")
        .expect("the object root includes its selected object");
    root
}

/// Resolve a caller root for the usual litmus protocol subject. `key` is the
/// selected member of `population` (for example `cores/core` or `cells/x`).
pub(crate) fn litmus_root(
    source: &str,
    protocol: &str,
    object_type: &str,
    population: &str,
    key: &str,
) -> Value {
    let checked = crate::litmus::package_called("recording-fixture", source);
    let documents = crate::litmus::Documents::new();
    let subject = documents.subject(&checked, protocol, &[]);
    let system =
        ModelSystem::new(subject.model.simulation).expect("the selected litmus model is admitted");
    caller_root(
        &system,
        &crate::litmus::key(object_type),
        &ModelInstance {
            population: crate::litmus::key(population),
            key: key.to_owned(),
        },
    )
}

/// Resolve a caller root for the fill protocol fixture.
pub(crate) fn fill_root(source: &str, protocol: &str, over: &str) -> Value {
    let checked = crate::fill::package(source);
    let mut documents = crate::fill::Documents::new();
    let initial = documents.start("recording-fixture", &[(over, 0)]);
    let subject = crate::fill::subject(&checked, &documents, vec![initial], protocol, over);
    let system =
        ModelSystem::new(subject.model.simulation).expect("the selected fill model is admitted");
    caller_root(
        &system,
        &crate::fill::key("Cell"),
        &ModelInstance {
            population: crate::fill::key("cells"),
            key: over.to_owned(),
        },
    )
}
