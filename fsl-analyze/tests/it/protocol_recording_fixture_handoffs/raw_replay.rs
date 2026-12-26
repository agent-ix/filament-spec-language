// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public raw replay compares required checked targets on both original routes.

use super::*;
use fsl_analyze::protocol_analysis::conformance::{
    replay_counterexample, ConformanceCounterexample, ConformanceReplay, ConformanceReplaySelection,
};
use fsl_replay::ReplayLimits;

const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/fill";
protocol R using pp over (k: M::Cell) on origin {
role w on M::Cell;
run sequence Main { event Work by w as (worked: Boolean) { worked }; }
finish Done as (d: Boolean) { d };
}
"#;

#[test]
#[trace("FR-991-AC-4", "FR-895-AC-60")]
fn genuine_source_and_package_raw_replay_checks_observed_and_absent_deciding_nodes() {
    with_fixture_routes_and_unbound_subject_for(
        SOURCE,
        "R",
        FixtureModel::Fill,
        None,
        |route, _, _, _, cancel, _, subject, original| {
            let protocol = original
                .checked()
                .protocol("R")
                .expect("actual checked protocol");
            let keys = original
                .checked()
                .protocol_node_keys("R")
                .expect("actual checked key owner");
            let work = protocol
                .controls()
                .controls()
                .iter()
                .find(|control| control.name() == "Work")
                .expect("authored Work declaration")
                .node();
            let work = keys.nodes()[&work].clone();
            let finish =
                keys.nodes()[&protocol.finish().as_ref().expect("declared Finish").0].clone();
            let execution = fsl_foundation::WorkflowInstanceKey::try_new(
                "raw-replay".to_owned(),
                vec![0, 255, 128],
            )
            .expect("explicit selected opaque workflow key");
            let observed = json!({"format":"filament.protocol-recording/1", "protocol":"R",
                "execution_instance":execution,
                "observations":[{"kind":"event","node":"R::Main::Work","role":"w","record":false}],
                "local_order":{"w":[0]}, "correlations":[], "closure":{"state":"open","premises":[]}});
            let replay = |recording: &Value, position, deciding_node| {
                let root = crate::route::TestRoot::with_cancel(cancel);
                replay_counterexample(
                    ConformanceReplaySelection::Recording {
                        subject,
                        limits: ReplayLimits::default(),
                        exec: &mut root.exec(),
                        selected_execution_instance: Some(&execution),
                        selected_workflow_bindings: None,
                    },
                    &ConformanceCounterexample::Recording {
                        recording: serde_json::to_vec(recording).expect("raw fixture recording"),
                        trace_position: position,
                        deciding_node,
                    },
                    &mut root.exec(),
                )
            };
            assert_eq!(
                replay(&observed, Some(0), work.clone()).expect(route),
                ConformanceReplay::Reproduced,
                "{route}"
            );
            assert!(
                matches!(
                    replay(&observed, Some(0), finish.clone()).expect(route),
                    ConformanceReplay::ReplayParity { .. }
                ),
                "{route}: wrong actual target"
            );
            assert!(
                matches!(
                    replay(&observed, Some(1), work.clone()).expect(route),
                    ConformanceReplay::ReplayParity { .. }
                ),
                "{route}: wrong array position"
            );
            let closed = json!({"format":"filament.protocol-recording/1", "protocol":"R",
                "execution_instance":execution,
                "observations":[{"kind":"event","node":"R::Main::Work","role":"w","record":true}],
                "local_order":{"w":[0]}, "correlations":[],
                "closure":{"state":"closed","premises":[{"kind":"execution","node":"R::Done"}]}});
            assert_eq!(
                replay(&closed, None, finish.clone()).expect(route),
                ConformanceReplay::Reproduced,
                "{route}: actual closed absence"
            );
            assert!(
                matches!(
                    replay(&closed, None, work).expect(route),
                    ConformanceReplay::ReplayParity { .. }
                ),
                "{route}: refuted/None does not replace checked target"
            );
            let mut missing_premise = closed.clone();
            missing_premise["closure"]["premises"] = json!([]);
            let refused = replay(&missing_premise, None, finish.clone())
                .expect_err("missing actual closure premise is an admission defect");
            assert_eq!(refused.code().code(), "invalid_runtime_input");
            assert_eq!(refused.cause(), "invalid-value");
            let mut open = closed;
            open["closure"] = json!({"state":"open","premises":[]});
            assert!(
                matches!(
                    replay(&open, None, finish.clone()).expect(route),
                    ConformanceReplay::ReplayParity { .. }
                ),
                "{route}: open absence"
            );
        },
        |subject, original, cancel| {
            assert!(subject.model.simulation.input.source_package().is_none());
            assert!(subject.model.simulation.input.reference_budget().is_none());
            let protocol = original
                .checked()
                .protocol("R")
                .expect("actual original protocol");
            let finish = original
                .checked()
                .protocol_node_keys("R")
                .expect("original checked keys")
                .nodes()[&protocol.finish().as_ref().expect("declared Finish").0]
                .clone();
            let execution = fsl_foundation::WorkflowInstanceKey::try_new(
                "raw-replay".to_owned(),
                vec![0, 255, 128],
            )
            .expect("explicit original selection");
            let recording = json!({"format":"filament.protocol-recording/1", "protocol":"R", "execution_instance":execution,
                "observations":[], "local_order":{}, "correlations":[], "closure":{"state":"open","premises":[]}});
            let root = crate::route::TestRoot::with_cancel(cancel);
            let refused = replay_counterexample(
                ConformanceReplaySelection::Recording {
                    subject,
                    limits: ReplayLimits::default(),
                    exec: &mut root.exec(),
                    selected_execution_instance: Some(&execution),
                    selected_workflow_bindings: None,
                },
                &ConformanceCounterexample::Recording {
                    recording: serde_json::to_vec(&recording).expect("valid original recording"),
                    trace_position: None,
                    deciding_node: finish,
                },
                &mut root.exec(),
            )
            .expect_err(
                "the same original package owner has no invocation allowance in this phase",
            );
            assert_eq!(refused.code().code(), "unsupported_construct");
            assert_eq!(refused.cause(), "not-yet-implemented");
        },
    );
}

#[test]
#[trace("FR-991-AC-4", "FR-895-AC-60", "FR-895-AC-62", "FSpec-FR-737-AC-14")]
fn genuine_source_and_package_raw_absence_counts_distinct_registrations_without_counting_replay_aliases(
) {
    use fsl_analyze::protocol_analysis::recording::recording_assessment_decision;
    // Two distinct forward occurrences are legal only in an actual declared
    // bounded repeat. Evidence/replay counts still exceed two without the
    // production action-kind fix; this bound does not hide that defect.
    let repeated = PAY
        .replace(
            "compensate Refund for Main::Paid",
            "compensate Refund for Main::Loop::Body::Paid",
        )
        .replace(
            "effect Paid of Main::C",
            "effect Paid of Main::Loop::Body::C",
        )
        .replace(
            "run sequence Main {",
            "run sequence Main { repeat Loop by w visible () max 2 while { true } sequence Body {",
        )
        .replace(
            "\n}\nfinish Done",
            "\n} exhausted sequence Out { } }\nfinish Done",
        );
    with_fixture_routes_and_subject_for(
        &repeated,
        "Pay",
        FixtureModel::Fill,
        Some(("c", "s")),
        |route, _, system, budget, cancel, definitions, subject, original| {
            let mut baseline = authored_checkpoint(
                system,
                budget,
                cancel,
                definitions.get(&0).expect("original Refund definition"),
                FinalCheckpoint::Recovered,
            );
            // These controls assert raw registrations and clock readings. They
            // deliberately make no native-validity claim for a second registration.
            baseline.as_object_mut().unwrap().remove("lifecycle");
            for observation in baseline["observations"].as_array_mut().unwrap() {
                let node = observation["node"]
                    .as_str()
                    .expect("authored declared node");
                observation["node"] = json!(node.replace("Pay::Main::", "Pay::Main::Loop::Body::"));
            }
            baseline["closure"] = json!({"state":"closed","premises":[
                {"kind":"execution","node":"Pay::Done"},
                {"kind":"workflow","node":"Pay::Main::Loop::Body::Paid"}
            ]});
            for observation in baseline["observations"].as_array_mut().unwrap() {
                observation["clocks"] = json!({"c":1});
            }
            let reset_order = |recording: &mut Value| {
                let count = recording["observations"].as_array().unwrap().len();
                recording["local_order"] = json!({"w":(0..count).collect::<Vec<_>>()});
            };
            reset_order(&mut baseline);
            let effect = baseline["observations"]
                .as_array()
                .unwrap()
                .iter()
                .position(|observation| observation["kind"] == "effect")
                .expect("original effect");
            let mut equal = baseline.clone();
            let replayed = equal["observations"][effect].clone();
            equal["observations"]
                .as_array_mut()
                .unwrap()
                .insert(effect + 1, replayed);
            reset_order(&mut equal);
            let mut distinct = baseline.clone();
            let mut second = baseline["observations"].as_array().unwrap().clone();
            for observation in &mut second {
                if let Some(keys) = observation.get_mut("keys").and_then(Value::as_object_mut) {
                    for value in keys.values_mut() {
                        if let Some(text) = value.as_str() {
                            *value = json!(text.replace("-1", "-2"));
                        }
                    }
                }
                if observation["kind"] == "effect" {
                    let ordinal = observation["occurrence"]["ordinal"]
                        .as_u64()
                        .expect("actual raw complete BEO ordinal");
                    observation["occurrence"]["ordinal"] = json!(ordinal + 1);
                }
            }
            distinct["observations"]
                .as_array_mut()
                .unwrap()
                .extend(second);
            reset_order(&mut distinct);
            let protocol = original
                .checked()
                .protocol("Pay")
                .expect("actual declared protocol");
            let finish = original
                .checked()
                .protocol_node_keys("Pay")
                .expect("actual checked key owner")
                .nodes()[&protocol.finish().as_ref().expect("declared Finish").0]
                .clone();
            let execution = fsl_foundation::WorkflowInstanceKey::try_new(
                "test/workflow".into(),
                EXECUTION_INSTANCE.to_vec(),
            )
            .unwrap();
            for (name, recording, eligible) in [
                ("baseline", &baseline, true),
                ("equal complete-key replay", &equal, true),
                ("distinct registrations", &distinct, false),
            ] {
                let bytes = serde_json::to_vec(recording).unwrap();
                let (assessed, same_node, actual_eligibility) = recording_assessment_decision(
                    &subject.model.simulation.input,
                    "Pay",
                    &bytes,
                    fsl_analyze::protocol_analysis::recording::RecordingDecisionSelection {
                        population: None,
                        capacities: &subject.capacities,
                        compensation_limits: &Default::default(),
                        execution_instance: Some(&execution),
                        workflow_bindings: None,
                    },
                    &finish,
                    &mut crate::route::TestRoot::with_cancel(cancel).exec(),
                )
                .unwrap_or_else(|error| panic!("{route}/{name}: original raw admission: {error}"));
                assert_eq!(
                    assessed.trace_position(),
                    None,
                    "{route}/{name}: no observed separating position; rows={:?}",
                    assessed.obligations()
                );
                if eligible {
                    assert_eq!(assessed.global().label, "refuted", "{route}/{name}");
                    assert!(
                        same_node,
                        "{route}/{name}: original selected target is actual Finish: {:?}",
                        assessed.obligations()
                    );
                } else {
                    use fsl_analyze::protocol_analysis::recording::RecordingVerdict;
                    assert_eq!(assessed.global().label, "inconclusive", "{route}/{name}");
                    assert_eq!(
                        assessed.global().cause.as_deref(),
                        Some("incomplete-closure-scope"),
                        "{route}/{name}"
                    );
                    assert!(!assessed.global().complete, "{route}/{name}");
                    assert!(
                        !same_node,
                        "{route}/{name}: no actual deciding Finish exists"
                    );
                    let closure: Vec<_> = assessed
                        .obligations()
                        .iter()
                        .filter(|row| row.obligation.kind == "closure")
                        .collect();
                    assert!(!closure.is_empty(), "{route}/{name}");
                    assert!(
                        closure
                            .iter()
                            .all(|row| row.verdict == RecordingVerdict::Pending
                                && row.cause.is_none()
                                && row.witness.is_empty()),
                        "{route}/{name}: actual unresolved closure rows: {closure:?}"
                    );
                    let finish_name = format!(
                        "Pay::{}",
                        protocol
                            .finish()
                            .as_ref()
                            .expect("actual declared Finish")
                            .1
                    );
                    let missing_finish: Vec<_> = assessed
                        .obligations()
                        .iter()
                        .filter(|row| {
                            row.obligation.kind == "constraint"
                                && row.obligation.node.as_deref() == Some(finish_name.as_str())
                        })
                        .collect();
                    assert!(!missing_finish.is_empty(), "{route}/{name}");
                    assert!(missing_finish.iter().all(|row| row.verdict == RecordingVerdict::Pending
                        && row.cause.is_none() && row.witness.is_empty()),
                        "{route}/{name}: the unobserved Finish has no complete scope: {missing_finish:?}");
                    assert!(
                        assessed
                            .obligations()
                            .iter()
                            .filter(|row| !row.witness.is_empty())
                            .all(|row| row.verdict == RecordingVerdict::Satisfied),
                        "{route}/{name}: all observed actions are satisfied: {:?}",
                        assessed.obligations()
                    );
                }
                assert_eq!(actual_eligibility, eligible, "{route}/{name}");
                let root = crate::route::TestRoot::with_cancel(cancel);
                let actual = replay_counterexample(
                    ConformanceReplaySelection::Recording {
                        subject,
                        limits: ReplayLimits::default(),
                        exec: &mut root.exec(),
                        selected_execution_instance: Some(&execution),
                        selected_workflow_bindings: None,
                    },
                    &ConformanceCounterexample::Recording {
                        recording: bytes,
                        trace_position: None,
                        deciding_node: finish.clone(),
                    },
                    &mut root.exec(),
                )
                .unwrap();
                if eligible {
                    assert_eq!(actual, ConformanceReplay::Reproduced, "{route}/{name}");
                } else {
                    assert!(
                        matches!(actual, ConformanceReplay::ReplayParity { .. }),
                        "{route}/{name}"
                    );
                }
            }
        },
    );
}
