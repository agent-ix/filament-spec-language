// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine closed recording publication and its actual caller-root witness.

use super::*;
use base64::Engine as _;
use fsl_analyze::protocol_analysis::conformance::{
    replay_counterexample, ConformanceCounterexample, ConformanceReplay,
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
                .graph()
                .protocol("Pay")
                .expect("original checked protocol");
            let finish = &package.graph().protocol_node_keys("Pay").unwrap().nodes
                [&protocol.finish.as_ref().unwrap().0];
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
                let bytes = base64::engine::general_purpose::STANDARD.decode(body["recording"].as_str().unwrap()).unwrap();
                assert_eq!(replay_counterexample(subject, &ConformanceCounterexample::Recording{recording:bytes,trace_position:None,deciding_node:target},
                    None, fsl_replay::ReplayLimits::default(), cancel, Some(&execution), None).unwrap(), ConformanceReplay::Reproduced);
                let limits = AnalyzeReadLimits{bytes:16_777_216,items:1,replay_cases:0};
                reader.read_recording_result(&result.value.to_bytes().unwrap(), limits).expect("the SAME original contextual reader admits its published witness");
            }).expect("real Source/package original operation");
        },
    );
}
