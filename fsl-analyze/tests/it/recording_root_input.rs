// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recording caller roots use original model objects and shared request admission.

use filament_checked::key::DeclarationKey;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::{RuntimeValuePath, ValuePathSubject};
use fsl_replay_base::test_support::FixtureContext;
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
    let fixture = FixtureContext::new();
    let declared = system
        .reference_model()
        .type_identity(object_type)
        .expect("the original checked model declares the selected object type");
    let object = system
        .written_reference(declared, instance, fixture.bounds(), fixture.storage())
        .expect("the original reference fits fixture bounds")
        .expect("the original model admits the selected object");
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let output_storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 16_777_216);
    let mut path = fsl_replay::runtime_value_path_json(
        &RuntimeValuePath {
            observation,
            subject: ValuePathSubject::Object(object),
            steps: Vec::new(),
        },
        Some(&mut output_owner),
        &fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), &output_storage),
    )
    .expect("the admitted fixture path has a wire representation");
    path.as_object_mut()
        .expect("the existing runtime path writer emits an object")
        .remove("root")
        .expect("the existing runtime path carries its root")
}

fn recording_item(root: Option<Value>) -> Value {
    recording_item_for(root, "root-recording")
}

fn recording_item_for(root: Option<Value>, identity: &str) -> Value {
    let mut item = json!({"claim":"Pay", "kind":"global-conformance",
        "recording":{"authority":"test","identity":identity},
        "execution_instance":{"authority":"test/workflow","kind":"workflow-instance","identity":[119,45,49]}});
    if let Some(root) = root {
        item["assessed_root"] = root;
    }
    item
}

fn run_selection(ws: &Workspace, route: &str, items: Vec<Value>) -> Run {
    let recording = json!({"format":"filament.protocol-recording/1",
        "identity":{"authority":"test","identity":"root-recording"},
        "protocol":"Pay",
        "execution_instance":{"authority":"test/workflow","kind":"workflow-instance","identity":[119,45,49]},
        "observations":[],"local_order":{},"correlations":[],
        "closure":{"state":"open","premises":[]}});
    run_selection_with_recording(ws, route, items, &recording)
}

fn run_selection_with_recording(
    ws: &Workspace,
    route: &str,
    items: Vec<Value>,
    recording: &Value,
) -> Run {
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
    ws.write("root-recording.json", recording.to_string().as_bytes());
    request["request"]["documents"]
        .as_array_mut()
        .expect("the genuine request supplies its model snapshots")
        .push(json!({"file":"root-recording.json"}));
    let path = ws.write("root-selection.json", request.to_string().as_bytes());
    analyze(&path)
}

fn routes_with_minimal_recording(check: impl Fn(&str, &Workspace, &ModelSystem<'_>, Value, Value)) {
    use crate::protocol_recording_fixture_handoffs::{with_fixture_routes_for, FixtureModel};
    const PAY_NO_OP: &str = r#"language "ix:native" edition "1-draft";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/fill";
protocol Pay using pp over (k: M::Cell) on origin {
role w on M::Cell;
run sequence Main { }
finish Done as (done: Boolean) { done };
}
"#;
    with_fixture_routes_for(
        PAY_NO_OP,
        "Pay",
        FixtureModel::Fill,
        None,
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
            let recording = json!({"format":"filament.protocol-recording/1",
                "identity":{"authority":"test","identity":"root-recording"},
                "protocol":"Pay",
                "execution_instance":{"authority":"test/workflow","kind":"workflow-instance","identity":[119,45,49]},
                "observations":[],"local_order":{},"correlations":[],
                "lifecycle":{"initial_state":0,"prefix":[],"bindings":[],
                    "horizon":{"observations":0,"checkpoint":0}},
                "closure":{"state":"open","premises":[]}});
            check(route, ws, system.model(), root, recording);
        },
    );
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
    routes_with_minimal_recording(|route, ws, _, root, recording| {
        let mut other = root.clone();
        other["observation"]["identity"] = json!("another-caller-claim");
        let recording_identity = recording["identity"]["identity"]
            .as_str()
            .expect("the authored recording carries its document identity");
        let run = run_selection_with_recording(
            ws,
            route,
            vec![
                recording_item_for(Some(root.clone()), recording_identity),
                recording_item_for(Some(other.clone()), recording_identity),
            ],
            &recording,
        );
        let first = run.item(0);
        let second = run.item(1);
        assert_eq!(first["request"]["assessed_root"], root, "{route}: {first}");
        assert_eq!(
            second["request"]["assessed_root"], other,
            "{route}: {second}"
        );
        assert_eq!(first["request"]["claim"], second["request"]["claim"]);
        assert_ne!(first["request"], second["request"]);
    });
}

#[test]
#[trace("FR-990-AC-16", "FR-990-AC-17", "FR-990-AC-19")]
fn recording_payload_publication_preserves_original_rows_and_actual_recovery_summaries() {
    use crate::protocol_recording_fixture_handoffs::{
        authored_checkpoint, with_fixture_routes, FinalCheckpoint,
    };
    use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
    use fsl_analyze::protocol_analysis::recording::recording_assessment_native;
    with_fixture_routes(|route, ws, system, budget, cancel, definition| {
        for (checkpoint, expected_outcome) in [
            (FinalCheckpoint::Recovered, "recovered"),
            (FinalCheckpoint::Unrecovered, "unrecovered"),
            (FinalCheckpoint::Activated, "pending"),
        ] {
            let recording = authored_checkpoint(system, budget, cancel, definition, checkpoint);
            let selected: fsl_foundation::WorkflowInstanceKey =
                serde_json::from_value(recording["execution_instance"].clone())
                    .expect("the fixture's actual selected opaque key");
            let recording_identity = fsl_semantics::model::observation::DocumentRef {
                authority: recording["identity"]["authority"]
                    .as_str()
                    .expect("the provisioned recording's actual authority")
                    .to_owned(),
                identity: recording["identity"]["identity"]
                    .as_str()
                    .expect("the provisioned recording's actual identity")
                    .to_owned(),
            };
            let assessment = recording_assessment_native(
                system,
                &serde_json::to_vec(&recording).unwrap(),
                &recording_identity,
                fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
                    compensation_limits: &Default::default(),
                    execution_instance: Some(&selected),
                    workflow_bindings: None,
                },
                budget,
                &mut crate::route::TestRoot::with_cancel(cancel).exec(),
                NativeJoinLocus {
                    source: NativeJoinLocusSource::PreparationOutput(0),
                    form: "recording-publication-original-oracle",
                },
            )
            .expect("original source/package assessment of actual native fixture actions");
            let native = assessment
                .native_facts()
                .expect("original native assessment owner");
            assert!(native.evidence_refusal().is_none(), "{route}");
            assert!(native.prefix_refusal().is_none(), "{route}");
            assert!(native.owner_refusal().is_none(), "{route}");
            let summaries = native
                .instance_recovery()
                .expect("actual complete original coverage");
            assert_eq!(summaries.len(), 1, "{route}");
            assert_eq!(
                serde_json::to_value(summaries).unwrap(),
                json!([
                    {"instance":selected,"outcome":expected_outcome}
                ]),
                "{route}"
            );
            let mut expected_rows = serde_json::to_value(assessment.obligations()).unwrap();
            for row in expected_rows.as_array_mut().unwrap() {
                row["basis"] = json!("observed");
                // Existing public obligation spellings differ from the assessment's kinds.
                match row["obligation"]["kind"].as_str() {
                    Some("causal-edge") => row["obligation"]["kind"] = json!("causal-order"),
                    Some("join") => row["obligation"]["kind"] = json!("control"),
                    _ => {}
                }
            }
            let root = caller_root(
                system.model(),
                &crate::fill::key("Cell"),
                &crate::fill::instance("c"),
                fsl_replay::ObservationIdentity {
                    authority: "test/publication-claim".into(),
                    identity: "caller-selected-root".into(),
                },
            );
            let request_file = if route == "source" {
                "analyze.json"
            } else {
                "package-analyze.json"
            };
            let mut request: Value =
                serde_json::from_slice(&std::fs::read(ws.path(request_file)).unwrap()).unwrap();
            request["request"]["items"][0]["recording"] = recording["identity"].clone();
            request["request"]["items"][0]["assessed_root"] = root;
            request["request"]["items"][0]["execution_instance"] =
                serde_json::to_value(&selected).unwrap();
            request["request"]["documents"]
                .as_array_mut()
                .unwrap()
                .push(json!({
                    "file":"publication-recording.json", "identity":recording["identity"]
                }));
            ws.write(
                "publication-recording.json",
                serde_json::to_vec(&recording).unwrap().as_slice(),
            );
            let path = ws.write(
                "publication-request.json",
                serde_json::to_vec(&request).unwrap().as_slice(),
            );
            let run = crate::analyze_cli_support::analyze_under(
                &path,
                &[
                    (fsl_foundation::Setting::I2NativeJoinStorage, 1_000_000_000),
                    (fsl_foundation::Setting::I2ReadStorageBytes, 1_000_000_000),
                ],
            );
            let item = run.item(0);
            assert_eq!(item["obligations"], expected_rows, "{route}: {item}");
            assert_eq!(
                item["closure"],
                serde_json::to_value(assessment.closure()).unwrap(),
                "{route}: {item}"
            );
            assert_eq!(item["recording"], recording["identity"], "{route}: {item}");
            assert_eq!(
                item["instance_recovery"],
                json!([
                    {"instance":selected,"outcome":expected_outcome}
                ]),
                "{route}: {item}"
            );
            // These recordings have an open logical closure. Complete native
            // coverage of their actions does not prove global conformance.
            assert_eq!(assessment.closure().state, "open");
            assert_eq!(item["global"]["complete"], false, "{route}: {item}");
            assert_ne!(item["global"]["label"], "proved", "{route}: {item}");
        }
    });
}
