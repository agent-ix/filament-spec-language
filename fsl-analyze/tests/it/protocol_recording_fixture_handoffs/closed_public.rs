// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine closed recording publication and its actual caller-root witness.

use super::*;
use base64::Engine as _;
use fsl_analyze::protocol_analysis::conformance::{
    replay_counterexample, ConformanceReplaySelection, ConformanceCounterexample, ConformanceReplay,
};
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, AnalyzeReadLimits, CommandLimits, RunLimits};

fn caller_limits() -> CommandLimits {
    let mut limits = CommandLimits::analyze();
    for setting in [
        fsl_foundation::Setting::I2WorkUnits,
        fsl_foundation::Setting::I2NativeJoinStorage,
        fsl_foundation::Setting::I2ReadStorageBytes,
    ] {
        assert!(fsl_foundation::SettingLimits::set_bound(
            &mut limits,
            setting,
            1_000_000_000
        ));
    }
    limits
}

#[test]
#[trace(
    "FR-895-AC-60",
    "FR-895-AC-61",
    "FR-896-AC-12",
    "FR-991-AC-4",
    "FR-621-AC-35"
)]
fn closed_source_and_package_publish_the_actual_finish_absence_witness_and_replay_it() {
    with_fixture_routes_and_subject_for(
        PAY,
        "Pay",
        FixtureModel::Fill,
        Some(("c", "s")),
        |route, ws, system, budget, cancel, definitions, subject, package| {
            let mut recording = authored_checkpoint(
                system,
                budget,
                cancel,
                &definitions[&0],
                FinalCheckpoint::Recovered,
            );
            recording["closure"] = json!({"state":"closed","premises":[
                {"kind":"execution","node":"Pay::Done"},
                {"kind":"workflow","node":"Pay::Main::Paid"}
            ]});
            for observation in recording["observations"].as_array_mut().unwrap() {
                observation["clocks"] = json!({"c":1});
            }
            let protocol = package
                .checked()
                .protocol("Pay")
                .expect("original checked protocol");
            let finish = &package.checked().protocol_node_keys("Pay").unwrap().nodes()
                [&protocol.finish().as_ref().unwrap().0];
            let execution: fsl_foundation::WorkflowInstanceKey =
                serde_json::from_value(recording["execution_instance"].clone()).unwrap();
            let (assessment, matched, eligible) =
                fsl_analyze::protocol_analysis::recording::recording_assessment_decision(
                    &subject.model.simulation.input,
                    "Pay",
                    &serde_json::to_vec(&recording).unwrap(),
                    None,
                    &subject.capacities,
                    &Default::default(),
                    Some(&execution),
                    None,
                    finish,
                    cancel,
                )
                .expect("the actual original checked owner decides Finish");
            assert_eq!(assessment.global.label, "refuted", "{route}");
            assert_eq!(assessment.trace_position, None, "{route}");
            assert!(
                matched && eligible,
                "{route}: real missing Finish with complete prerequisites"
            );
            let root = crate::recording_root_input::caller_root(
                system.model(),
                &crate::fill::key("Cell"),
                &crate::fill::instance("c"),
                fsl_replay::ObservationIdentity {
                    authority: "test/closed-root".into(),
                    identity: "actual-caller".into(),
                },
            );
            let request_name = if route == "source" {
                "analyze.json"
            } else {
                "package-analyze.json"
            };
            let mut request: Value =
                serde_json::from_slice(&std::fs::read(ws.path(request_name)).unwrap()).unwrap();
            request["request"]["items"][0]["recording"] = recording["identity"].clone();
            request["request"]["items"][0]["execution_instance"] =
                recording["execution_instance"].clone();
            request["request"]["items"][0]["assessed_root"] = root.clone();
            request["request"]["documents"]
                .as_array_mut()
                .unwrap()
                .push(json!({"file":"closed-recording.json","identity":recording["identity"]}));
            ws.write(
                "closed-recording.json",
                &serde_json::to_vec(&recording).unwrap(),
            );
            let path = ws.write(
                "closed-request.json",
                &serde_json::to_vec(&request).unwrap(),
            );
            command::with_analyze_execution(&path, RunLimits::default(), &caller_limits(), &crate::analyze_cli_support::Fr290,
                Vec::new(), &ProviderOptions::default(), &Cancel::new(), |operation| {
                let (reader, compute) = operation.into_parts();
                let result = compute.execute().expect("one actual closed recording computation");
                let document = result.value.as_value();
                let item = &document["items"][0];
                assert_eq!(item["record"]["result"], "refuted", "{route}: {item}");
                assert_eq!(item["instance_recovery"][0]["outcome"], "recovered", "{route}");
                assert_eq!(item["global"]["label"], "refuted", "{route}");
                let body = &item["counterexample"];
                assert_eq!(body["kind"], "recording");
                assert!(body.get("trace_position").is_none(), "eligible absence has no array index");
                let witness = &body["separating_witness"];
                assert_eq!(witness["value_path"]["root"], root, "actual original typed caller root");
                assert!(witness.get("trace_position").is_none());
                let target = fsl_replay::read_native_protocol_node_key(system, budget, cancel,
                    witness["deciding_element"].as_str().expect("actual checked node text"),
                    filament_contract_model::NativeJoinLocus{source:filament_contract_model::NativeJoinLocusSource::PreparationOutput(0), form:"closed-public-witness"})
                    .expect("original node reader");
                assert_eq!(&target, finish);
                let bytes = base64::engine::general_purpose::STANDARD.decode(body["recording"].as_str().unwrap()).unwrap();replay_counterexample(ConformanceReplaySelection::Recording {
                    subject: subject, limits: fsl_replay::ReplayLimits::default(), cancel: cancel,
                    selected_execution_instance: Some(&execution), selected_workflow_bindings: None,
                }, &ConformanceCounterexample::Recording{recording:bytes,trace_position:None,deciding_node:target})cel, Some(&execution), None).unwrap(), ConformanceReplay::Reproduced);
                let limits = AnalyzeReadLimits{bytes:16_777_216,items:1,replay_cases:0};
                reader.read_recording_result(&result.value.to_bytes().unwrap(), limits).expect("the SAME original contextual reader admits its published witness");
            }).expect("real Source/package original operation");
        },
    );
}

#[test]
#[trace("FSpec-FR-520-AC-22", "FSpec-FR-737-AC-4")]
fn source_and_package_raw_selected_key_refusal_names_its_first_actual_member() {
    with_fixture_routes_and_subject_for(
        PAY,
        "Pay",
        FixtureModel::Fill,
        Some(("c", "s")),
        |route, _, system, budget, cancel, definitions, subject, package| {
            let recording = authored_checkpoint(
                system,
                budget,
                cancel,
                &definitions[&0],
                FinalCheckpoint::Recovered,
            );
            let actual: fsl_foundation::WorkflowInstanceKey =
                serde_json::from_value(recording["execution_instance"].clone()).unwrap();
            let protocol = package.checked().protocol("Pay").unwrap();
            let finish = &package.checked().protocol_node_keys("Pay").unwrap().nodes()
                [&protocol.finish().as_ref().unwrap().0];
            let identity = fsl_foundation::WorkflowInstanceKey::try_new(
                actual.authority().to_owned(),
                b"other-opaque-key".to_vec(),
            )
            .unwrap();
            let authority = fsl_foundation::WorkflowInstanceKey::try_new(
                "other-authority".to_owned(),
                actual.identity().to_vec(),
            )
            .unwrap();
            let both = fsl_foundation::WorkflowInstanceKey::try_new(
                "other-authority".to_owned(),
                b"other-opaque-key".to_vec(),
            )
            .unwrap();
            for (selected, pointer) in [
                (identity, "/execution_instance/identity"),
                (authority, "/execution_instance/authority"),
                (both, "/execution_instance/authority"),
            ] {
                let error =
                    fsl_analyze::protocol_analysis::recording::recording_assessment_decision(
                        &subject.model.simulation.input,
                        "Pay",
                        &serde_json::to_vec(&recording).unwrap(),
                        None,
                        &subject.capacities,
                        &Default::default(),
                        Some(&selected),
                        None,
                        finish,
                        cancel,
                    )
                    .expect_err(
                        "ordinary raw header contradiction precedes assessment/native evidence",
                    );
                assert_eq!(error.code().code(), "invalid_runtime_input", "{route}");
                assert_eq!(error.cause(), "invalid-value", "{route}");
                assert_eq!(
                    error.pointer(),
                    Some(pointer),
                    "{route}: exact original typed member"
                );
                assert!(!error.is_lifecycle_evidence());
            }
        },
    );
}

#[test]
#[trace("FR-1052-AC-9", "FR-990-AC-19", "FR-895-AC-58")]
fn genuine_source_and_package_complete_proof_withholding_keeps_global_and_prefix_views_aligned() {
    const COMPLETE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/fill";
protocol Complete using pp over (k: M::Cell) on origin {
role w on M::Cell;
run sequence Main { event Work by w as (worked: Boolean) { worked }; }
finish Done as (done: Boolean) { done };
}
"#;
    with_fixture_routes_for(
        COMPLETE,
        "Complete",
        FixtureModel::Fill,
        None,
        |route, ws, system, _, _, _| {
            let (selector, initial) = system.initial_iter().enumerate().next().unwrap();
            let initial = initial.unwrap();
            let (work, after_work) = advance(system, &initial, |step| {
                step.kind() == StepKind::Event
                    && matches!(
                        step.binder_record(),
                        Some(filament_exact::Value::Boolean(true))
                    )
            });
            let (finish, after_finish) = advance(system, &after_work, |step| {
                step.kind() == StepKind::Finish
                    && matches!(
                        step.binder_record(),
                        Some(filament_exact::Value::Boolean(true))
                    )
            });
            let mut observed_work =
                authored_observation("event", "Complete::Main::Work", json!({}));
            observed_work["record"] = json!(true);
            let mut observed_finish = authored_observation("finish", "Complete::Done", json!({}));
            observed_finish["record"] = json!(true);
            let recording = json!({"format":"filament.protocol-recording/1","protocol":"Complete",
            "identity":{"authority":"test","identity":"recording"},
            "execution_instance":{"authority":"test/workflow","kind":"workflow-instance","identity":EXECUTION_INSTANCE},
            "observations":[observed_work,observed_finish],"local_order":{"w":[0,1]},"correlations":[],
            "closure":{"state":"closed","premises":[{"kind":"execution","node":"Complete::Done"}]},
            "lifecycle":{"initial_state":selector,"prefix":[raw_step(system,&work,&after_work),raw_step(system,&finish,&after_finish)],
                "bindings":[{"observation":0,"transition":0},{"observation":1,"transition":1}],
                "horizon":{"observations":2,"checkpoint":2}}});
            let root = crate::recording_root_input::caller_root(
                system.model(),
                &crate::fill::key("Cell"),
                &crate::fill::instance("c"),
                fsl_replay::ObservationIdentity {
                    authority: "test/complete-proof".into(),
                    identity: "original-caller".into(),
                },
            );
            let name = if route == "source" {
                "analyze.json"
            } else {
                "package-analyze.json"
            };
            let mut request: Value =
                serde_json::from_slice(&std::fs::read(ws.path(name)).unwrap()).unwrap();
            request["request"]["items"][0]["recording"] = recording["identity"].clone();
            request["request"]["items"][0]["execution_instance"] =
                recording["execution_instance"].clone();
            request["request"]["items"][0]["assessed_root"] = root;
            request["request"]["items"][0]["assessment"] = json!("incremental");
            request["request"]["documents"]
                .as_array_mut()
                .unwrap()
                .push(json!({"file":"complete-recording.json","identity":recording["identity"]}));
            ws.write(
                "complete-recording.json",
                &serde_json::to_vec(&recording).unwrap(),
            );
            let mut ordinary = None;
            for required in [false, true] {
                request["request"]["require_certified"] = json!(required);
                let path = ws.write(
                    "complete-request.json",
                    &serde_json::to_vec(&request).unwrap(),
                );
                command::with_analyze_execution(&path,RunLimits::default(),&caller_limits(),&crate::analyze_cli_support::Fr290,
                Vec::new(),&ProviderOptions::default(),&Cancel::new(),|operation| {
                let (reader,compute)=operation.into_parts();
                let result=compute.execute().expect("one genuine closed Work/Finish computation");
                let item=&result.value.as_value()["items"][0];
                let label=if required{"inconclusive"}else{"proved"};
                assert_eq!(item["record"]["result"],label,"{route}: {item}");
                assert_eq!(item["global"]["label"],label,"{route}: {item}");
                assert_eq!(item["global"]["complete"],!required);
                let prefixes=item["prefixes"].as_array().expect("actual native incremental prefixes");
                assert_eq!(prefixes.last().unwrap()["label"],label);
                if required {
                    assert!(prefixes.iter().all(|prefix|prefix["label"]!="proved"));
                    let original: &Value=ordinary.as_ref().expect("actual preceding unwithheld result");
                    assert_eq!(item["obligations"],original["obligations"]);
                    assert_eq!(item["closure"],original["closure"]);
                    assert_eq!(item["instance_recovery"],original["instance_recovery"]);
                    for (a,b) in prefixes.iter().zip(original["prefixes"].as_array().unwrap()) {
                        assert_eq!(a["obligations"],b["obligations"]);
                        assert_eq!(a["instance_recovery"],b["instance_recovery"]);
                    }
                }else{
                    assert_eq!(item["record"]["certification"],"uncertified");
                    ordinary=Some(item.clone());
                }
                reader.read_recording_result(&result.value.to_bytes().unwrap(),AnalyzeReadLimits{bytes:16_777_216,items:1,replay_cases:0})
                    .expect("SAME original contextual reader accepts its actual policy-specific views");
            }).expect("actual Source/package complete recording request");
            }
        },
    );
}
