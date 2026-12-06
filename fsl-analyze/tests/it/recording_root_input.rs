// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recording caller roots use original model objects and shared request admission.

use filament_checked::key::DeclarationKey;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::ModelSystem;
use fsl_foundation::witness::{RuntimeValuePath, ValuePathSubject};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, Run, Workspace};

/// A caller root resolved from the actual model owner used by a fixture route.
pub(crate) fn caller_root(
    system: &ModelSystem<'_>,
    object_type: &DeclarationKey,
    instance: &ModelInstance,
    observation: fsl_replay::ObservationIdentity,
) -> Value {
    let declared = system
        .reference_model()
        .type_identity(object_type)
        .expect("the original checked model declares the selected object type");
    let object = system
        .written_reference(declared, instance)
        .expect("the original model admits the selected object");
    let mut path = fsl_replay::runtime_value_path_json(&RuntimeValuePath {
        observation,
        subject: ValuePathSubject::Object(object),
        steps: Vec::new(),
    });
    path.as_object_mut()
        .expect("the existing runtime path writer emits an object")
        .remove("root")
        .expect("the existing runtime path carries its root")
}

fn recording_item(root: Option<Value>) -> Value {
    let mut item = json!({"claim":"Pay", "kind":"global-conformance",
        "recording":{"authority":"test","identity":"root-recording"},
        "execution_instance":{"authority":"test/workflow","kind":"workflow-instance","identity":[119,45,49]}});
    if let Some(root) = root {
        item["assessed_root"] = root;
    }
    item
}

fn run_selection(ws: &Workspace, route: &str, items: Vec<Value>) -> Run {
    let name = if route == "source" {
        "analyze.json"
    } else {
        "package-analyze.json"
    };
    let mut request: Value = serde_json::from_slice(
        &std::fs::read(ws.path(name)).expect("the genuine route owns its request"),
    )
    .expect("the original request is JSON");
    request["request"]["items"] = Value::Array(items);
    let recording = json!({"format":"filament.protocol-recording/1",
        "identity":{"authority":"test","identity":"root-recording"},
        "protocol":"Pay",
        "execution_instance":{"authority":"test/workflow","kind":"workflow-instance","identity":[119,45,49]},
        "observations":[],"local_order":{},"correlations":[],
        "closure":{"state":"open","premises":[]}});
    ws.write("root-recording.json", recording.to_string().as_bytes());
    request["request"]["documents"]
        .as_array_mut()
        .expect("the genuine request supplies its model snapshots")
        .push(json!({"file":"root-recording.json"}));
    let path = ws.write("root-selection.json", request.to_string().as_bytes());
    analyze(&path)
}

fn routes(check: impl Fn(&str, &Workspace, &ModelSystem<'_>, Value)) {
    crate::protocol_recording_fixture_handoffs::with_fixture_routes(
        |route, ws, system, _, _, _| {
            let root = caller_root(
                system.model(),
                &crate::fill::key("Cell"),
                &ModelInstance {
                    population: crate::fill::key("cells"),
                    key: "c".to_owned(),
                },
                fsl_replay::ObservationIdentity {
                    authority: "test".to_owned(),
                    identity: "caller-root".to_owned(),
                },
            );
            check(route, ws, system.model(), root);
        },
    );
}

fn refused(item: &Value, member: &str, cause: &str) {
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_runtime_input",
        "{item}"
    );
    assert_eq!(item["record"]["diagnostic"]["cause"], cause, "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["member"], member,
        "{item}"
    );
    assert!(
        item["record"].get("result").is_none(),
        "invalid request cannot execute: {item}"
    );
}

#[test]
#[trace("FR-896-AC-12", "FSpec-FR-331-AC-53")]
fn recording_roots_require_each_original_object_member_before_source_and_package_execution() {
    routes(|route, ws, _, root| {
        let mut items = vec![recording_item(None)];
        let mut members = vec!["assessed_root".to_owned()];
        for (parent, key) in [
            ("", "observation"),
            ("", "subject"),
            ("observation", "authority"),
            ("observation", "identity"),
            ("subject", "tag"),
            ("subject", "universe"),
            ("subject", "type"),
            ("subject", "object_identity"),
        ] {
            let mut missing = root.clone();
            let object = if parent.is_empty() {
                &mut missing
            } else {
                &mut missing[parent]
            };
            object.as_object_mut().unwrap().remove(key);
            items.push(recording_item(Some(missing)));
            members.push(if parent.is_empty() {
                format!("assessed_root.{key}")
            } else {
                format!("assessed_root.{parent}.{key}")
            });
        }
        let run = run_selection(ws, route, items);
        for (index, member) in members.iter().enumerate() {
            refused(&run.item(index), member, "missing-member");
        }
    });
}

#[test]
#[trace("FR-896-AC-12", "FSpec-FR-331-AC-52")]
fn recording_roots_reject_extra_members_wrong_subjects_and_every_behaviour_carriers() {
    routes(|route, ws, _, root| {
        let mut extra = root.clone();
        extra["extra"] = json!(true);
        let mut wrong = root.clone();
        wrong["subject"]["tag"] = json!("population");
        let mut malformed = root.clone();
        malformed["subject"]["universe"] = json!("a workflow label is not a universe");
        let behaviour = json!({"claim":"Pay","kind":"global-conformance","assessed_root":root});
        let run = run_selection(
            ws,
            route,
            vec![
                recording_item(Some(extra)),
                recording_item(Some(wrong)),
                recording_item(Some(malformed)),
                behaviour,
                recording_item(Some(Value::Null)),
            ],
        );
        for (index, member) in [
            (0, "assessed_root"),
            (1, "assessed_root.subject"),
            (2, "assessed_root.subject.universe"),
            (3, "assessed_root"),
            (4, "assessed_root"),
        ] {
            refused(&run.item(index), member, "invalid-value");
        }
    });
}

#[test]
#[trace("FR-896-AC-12", "FSpec-FR-351-AC-8")]
fn recording_request_echo_keeps_two_actual_caller_roots_and_the_same_checked_claim() {
    routes(|route, ws, _, root| {
        let mut other = root.clone();
        other["observation"]["identity"] = json!("another-caller-claim");
        let run = run_selection(
            ws,
            route,
            vec![
                recording_item(Some(root.clone())),
                recording_item(Some(other.clone())),
            ],
        );
        let first = run.item(0);
        let second = run.item(1);
        assert_eq!(first["request"]["assessed_root"], root, "{first}");
        assert_eq!(second["request"]["assessed_root"], other, "{second}");
        assert_eq!(first["request"]["claim"], second["request"]["claim"]);
        assert_ne!(first["request"], second["request"]);
    });
}
