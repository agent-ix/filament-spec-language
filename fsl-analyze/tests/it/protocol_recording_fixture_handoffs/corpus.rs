// SPDX-License-Identifier: AGPL-3.0-or-later
//! Candidate input preparation preserving authored compensation indices.

use super::{authored_checkpoint, export_recording_input, with_fixture_routes, FinalCheckpoint};
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::Value as NativeValue;
use fsl_analyze::protocol_analysis::recording::{
    recording_assessment_native, RecordingCause, RecordingVerdict,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::WorkflowInstanceKey;
use fsl_replay::ConformanceRecoveryOutcome;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::cell::Cell;
use std::path::Path;

use crate::analyze_cli_support::{analyze, Workspace};

/// Extend a closed execution from the original native checkpoint. Keep all
/// evidence indices fixed, including aliases in the retained-retry fixture.
fn append_finish(
    system: &super::ProtocolSystem<'_, super::Sc>,
    budget: &super::ReferenceBudget,
    cancel: &super::Cancel,
    recording: &mut Value,
    expected_summary: &str,
) {
    let lifecycle = &recording["lifecycle"];
    let initial = usize::try_from(lifecycle["initial_state"].as_u64().unwrap()).unwrap();
    let steps = lifecycle["prefix"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, step)| {
            fsl_replay::read_protocol_step(step, &format!("/lifecycle/prefix/{i}")).unwrap()
        })
        .collect::<Vec<_>>();
    let transition = steps.len();
    let finish = fsl_engine_protocol::protocol_analysis::with_producer_native_protocol_prefix(
        system,
        budget,
        initial,
        &steps,
        &mut crate::route::TestRoot::with_cancel(cancel).exec(),
        |verified| {
            let state = verified
                .checkpoint(transition)
                .expect("genuine final checkpoint");
            let (finish, post) = super::advance(system, state, |step| {
                step.kind() == super::StepKind::Finish
                    && matches!(step.binder_record(), Some(NativeValue::Boolean(true)))
            });
            assert_eq!(finish.finished_recovery_summary(), Some(expected_summary));
            super::raw_step(system, &finish, &post)
        },
    )
    .expect("the full prefix matches this original subject");
    let node = format!("{}::Done", system.protocol_name());
    let mut observed = super::authored_observation("finish", &node, json!({}));
    observed["record"] = json!(true);
    let observations = recording["observations"].as_array_mut().unwrap();
    let observation = observations.len();
    observations.push(observed);
    recording["local_order"]["w"]
        .as_array_mut()
        .unwrap()
        .push(json!(observation));
    let lifecycle = &mut recording["lifecycle"];
    lifecycle["prefix"].as_array_mut().unwrap().push(finish);
    lifecycle["bindings"]
        .as_array_mut()
        .unwrap()
        .push(json!({"observation": observation, "transition": transition}));
    lifecycle["horizon"] = json!({"observations": observation + 1, "checkpoint": transition + 1});
}

#[test]
#[trace("FR-217-AC-12", "FR-895-AC-52")]
fn source_and_package_closed_window_candidates_end_with_a_native_finish() {
    super::with_fixture_routes_for(
        super::await_window::SOURCE,
        "P",
        super::FixtureModel::Fill,
        Some(("c", "s")),
        |route, ws, system, budget, cancel, _| {
            for (id, clock, verdict) in [
                ("V1-PROT-019-positive", "1", RecordingVerdict::Satisfied),
                ("V1-PROT-019-adverse", "2", RecordingVerdict::Violated),
            ] {
                let mut recording = super::await_window::checkpoint(system, true, true);
                recording["identity"]["identity"] = json!("recording");
                recording["observations"][1]["clocks"]["c"] = json!(clock);
                append_finish(system, budget, cancel, &mut recording, "untriggered");
                let selected = WorkflowInstanceKey::try_new(
                    "test/workflow".into(),
                    super::EXECUTION_INSTANCE.to_vec(),
                )
                .unwrap();
                let assessed = recording_assessment_native(
                    system,
                    &serde_json::to_vec(&recording).unwrap(),
                    &fsl_semantics::model::observation::DocumentRef {
                        authority: "test".into(),
                        identity: "recording".into(),
                    },
                    fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
                        compensation_limits: &Default::default(),
                        execution_instance: Some(&selected),
                        workflow_bindings: None,
                    },
                    budget,
                    &mut crate::route::TestRoot::with_cancel(cancel).exec(),
                    NativeJoinLocus {
                        source: NativeJoinLocusSource::PreparationOutput(0),
                        form: "recording-window-candidate-input",
                    },
                )
                .unwrap_or_else(|error| panic!("{route}/{id}: {error}"));
                let row = assessed
                    .obligations()
                    .iter()
                    .find(|row| row.obligation.kind == "window")
                    .unwrap();
                assert_eq!(row.verdict, verdict);
                assert_eq!(row.witness, [1]);
                assert_eq!(
                    row.cause,
                    (clock == "2").then_some(RecordingCause::Unexpected)
                );
                let closure = assessed
                    .obligations()
                    .iter()
                    .find(|row| row.obligation.kind == "closure")
                    .expect("execution closure");
                assert_eq!(closure.verdict, RecordingVerdict::Satisfied);
                let instance = json!({"authority":"test/workflow","kind":"workflow-instance",
                    "identity":super::EXECUTION_INSTANCE});
                let mut window = json!({
                    "obligation":{"kind":"window","node":"P::Main::W1","instance":instance},
                    "verdict":"satisfied","basis":"observed","witness":[1]
                });
                if clock == "2" {
                    window["verdict"] = json!("violated");
                    window["cause"] = json!("unexpected");
                }
                let oracle = json!({"disposition":"value","value":{"items":[{
                    "request_index":0, "claim_name":"P",
                    "recording":{"authority":"test","identity":"recording"},
                    "obligations":[window],
                    "instance_recovery":[{"instance":instance,"outcome":"untriggered"}]
                }]}});
                export_recording_input(
                    route,
                    ws,
                    system,
                    super::FixtureModel::Fill,
                    &Path::new("/tmp/qsl4282-genuine-fixtures/corpus")
                        .join(id)
                        .join(route),
                    &recording,
                    &oracle,
                    fsl_replay::ObservationIdentity {
                        authority: "test/recording-claim".into(),
                        identity: id.into(),
                    },
                );
            }
        },
    );
}

#[test]
#[trace("FSpec-FR-059-AC-9")]
fn pinned_prot_019_package_vectors_are_strictly_admitted() {
    const VECTOR_IDS: [&str; 2] = [
        "V1-PROT-019-positive-package",
        "V1-PROT-019-adverse-package",
    ];
    const FIXTURES: &str = "proposals/conformance-corpus-v1/fixtures/";
    let corpus = crate::published_fspec::json(&format!("{FIXTURES}complete-v1.json"));

    for id in VECTOR_IDS {
        let vector = corpus["vectors"]
            .as_array()
            .expect("pinned corpus vectors")
            .iter()
            .find(|vector| vector["id"] == id)
            .unwrap_or_else(|| panic!("pinned FSpec vector {id} exists"));
        assert_eq!(vector["capability_id"], "V1-PROT-019", "{id}");
        assert_eq!(
            vector["subject"]["operation"],
            "recording-analysis",
            "{id}"
        );
        let case = id
            .strip_suffix("-package")
            .expect("the selected vector is the package route");
        let input_prefix = format!("inputs/{case}/");
        let workspace = Workspace::new("pinned-prot-019");
        let mut request_path = None;
        let mut checked_package_path = None;
        for file in vector["input"]["files"]
            .as_array()
            .expect("the pinned vector lists its package inputs")
        {
            let published_path = file["path"]
                .as_str()
                .unwrap_or_else(|| panic!("{id} input has a path"));
            let relative_path = published_path
                .strip_prefix(&input_prefix)
                .unwrap_or_else(|| panic!("{id} input stays under {input_prefix}"));
            let bytes = crate::published_fspec::file(&format!("{FIXTURES}{published_path}"));
            workspace.write(relative_path, bytes);
            if file["kind"] == "input" {
                request_path = Some(relative_path.to_owned());
            }
            if published_path.ends_with("/handoff/checked-package.json") {
                checked_package_path = Some(relative_path.to_owned());
            }
        }
        let checked_package_path =
            checked_package_path.unwrap_or_else(|| panic!("{id} names a checked package"));
        let package: Value = serde_json::from_slice(
            &std::fs::read(workspace.path(&checked_package_path))
                .unwrap_or_else(|error| panic!("read {id} checked package: {error}")),
        )
        .unwrap_or_else(|error| panic!("decode {id} checked package: {error}"));
        assert_eq!(
            package["checked_term_data"]["clause_population_bounds"],
            json!([]),
            "{id} retains empty clause population bounds"
        );
        assert_eq!(
            package["checked_term_data"]["clause_population_domains"],
            json!([]),
            "{id} retains empty clause population domains"
        );

        let expected_items = vector["expected"]["value"]["items"]
            .as_array()
            .unwrap_or_else(|| panic!("{id} authors result items"));
        assert_eq!(expected_items.len(), 1, "{id} authors one result item");
        let expected_item = &expected_items[0];
        let expected_window = expected_item["obligations"]
            .as_array()
            .expect("the pinned vector authors obligations")
            .iter()
            .find(|row| row["obligation"]["kind"] == "window")
            .unwrap_or_else(|| panic!("{id} authors a window obligation"));
        let expected_verdict = expected_window["verdict"]
            .as_str()
            .unwrap_or_else(|| panic!("{id} window verdict is text"));
        let expected_cause = expected_window["cause"].as_str();
        let expected_exit = match expected_verdict {
            "satisfied" => 0,
            "violated" => 10,
            other => panic!("{id} has an unexpected window verdict {other}"),
        };
        let request_path = request_path.unwrap_or_else(|| panic!("{id} names a request input"));
        let run = analyze(&workspace.path(&request_path));
        assert_eq!(run.exit, expected_exit, "{id}: {}", run.document());
        let document = run.document();
        assert_eq!(document["items"].as_array().map(Vec::len), Some(1), "{id}");
        let actual_item = &document["items"][0];
        let relevant_obligations = actual_item["obligations"]
            .as_array()
            .expect("the native result records obligations")
            .iter()
            .filter(|row| {
                matches!(
                    row.pointer("/obligation/kind").and_then(Value::as_str),
                    Some("channel-premise" | "window" | "compensation")
                )
            })
            .cloned()
            .collect::<Vec<_>>();
        let projected_item = json!({
            "request_index": actual_item["request_index"],
            "claim_name": actual_item["claim_name"],
            "recording": actual_item["recording"],
            "instance_recovery": actual_item["instance_recovery"],
            "obligations": relevant_obligations,
        });
        assert_authored_json(
            &projected_item,
            expected_item,
            &format!("{id}.expected.value.items[0]"),
        );
        assert_eq!(actual_item["recording"], expected_item["recording"], "{id}");
        assert_eq!(
            actual_item["instance_recovery"], expected_item["instance_recovery"],
            "{id}"
        );
        let obligation = actual_item["obligations"]
            .as_array()
            .expect("the result records obligations")
            .iter()
            .find(|row| row["obligation"]["kind"] == "window")
            .unwrap_or_else(|| panic!("{id} records its window obligation"));
        assert_eq!(
            obligation["verdict"], expected_window["verdict"],
            "{id}: {document}"
        );
        assert_eq!(
            obligation["cause"].as_str(), expected_cause,
            "{id}: {document}"
        );
        assert_eq!(
            obligation["witness"], expected_window["witness"],
            "{id}: {document}"
        );
    }
}

fn assert_authored_json(actual: &Value, expected: &Value, path: &str) {
    match expected {
        Value::Object(expected_fields) => {
            let actual_fields = actual
                .as_object()
                .unwrap_or_else(|| panic!("{path} is an object in the native result"));
            assert_eq!(actual_fields.len(), expected_fields.len(), "{path} key count");
            assert!(
                expected_fields.keys().all(|key| actual_fields.contains_key(key)),
                "{path} has exactly the authored keys"
            );
            for (key, expected_value) in expected_fields {
                assert_authored_json(
                    actual_fields
                        .get(key)
                        .unwrap_or_else(|| panic!("{path}.{key} is present in the native result")),
                    expected_value,
                    &format!("{path}.{key}"),
                );
            }
        }
        Value::Array(expected_values) => {
            let actual_values = actual
                .as_array()
                .unwrap_or_else(|| panic!("{path} is an array in the native result"));
            assert_eq!(actual_values.len(), expected_values.len(), "{path} length");
            for (index, expected_value) in expected_values.iter().enumerate() {
                assert_authored_json(
                    &actual_values[index],
                    expected_value,
                    &format!("{path}[{index}]"),
                );
            }
        }
        _ => assert_eq!(actual, expected, "{path}"),
    }
}

fn inactive_replay_checkpoint(system: &super::ProtocolSystem<'_, super::Sc>) -> Value {
    let bounds = super::native_fixture_bounds(system);
    let mut ctx = fsl_replay_spine::route::route_ctx(&bounds, crate::route::storage());
    let (selector, initial) = system
        .try_initial(&mut ctx)
        .expect("actual initial states")
        .into_iter()
        .enumerate()
        .next()
        .expect("actual initial selector");
    let (attempt, after_attempt) = super::advance(system, &initial, |step| {
        step.kind() == super::StepKind::Attempt
    });
    let (paid, after_paid) = super::advance(system, &after_attempt, |step| {
        step.business_effect().is_some()
    });
    let effect = paid.business_effect().unwrap();
    let path: Value = serde_json::from_slice(
        &filament_canonical::to_vec(effect.path(), filament_canonical::Limits::new(8_000_000))
            .unwrap(),
    )
    .unwrap();
    let mut registered = super::authored_observation(
        "effect",
        "Pay::Main::Paid",
        json!({"business_effect":"effect-1","attempt":"charge-1","registration":"registration-1"}),
    );
    registered["record"] = json!({"reference":{"population":"ix://test/fill/cells","key":"c"}});
    registered["occurrence"] = json!({"path":path,"ordinal":effect.ordinal()});
    let mut forward =
        super::authored_observation("attempt", "Pay::Main::C", json!({"attempt":"charge-1"}));
    forward["outcome"] = json!("successful");
    let (not_triggered, after_false) = super::advance(system, &after_paid, |step| {
        step.kind() == super::StepKind::Event
            && matches!(step.binder_record(), Some(NativeValue::Boolean(false)))
    });
    let mut false_event = super::authored_observation("event", "Pay::Main::Fail", json!({}));
    false_event["record"] = json!(false);
    let (finish, after_finish) = super::advance(system, &after_false, |step| {
        step.kind() == super::StepKind::Finish
            && matches!(step.binder_record(), Some(NativeValue::Boolean(true)))
    });
    assert_eq!(finish.finished_recovery_summary(), Some("untriggered"));
    let mut finished = super::authored_observation("finish", "Pay::Done", json!({}));
    finished["record"] = json!(true);
    json!({"format":"filament.protocol-recording/1","protocol":"Pay",
        "identity":{"authority":"test","identity":"recording"},
        "execution_instance":{"authority":"test/workflow","kind":"workflow-instance","identity":[119,45,49]},
        "observations":[registered.clone(),registered,forward,false_event,finished],
        "local_order":{"w":[2,0,1,3,4]},"correlations":[],
        "closure":{"state":"closed","premises":[
            {"kind":"execution","node":"Pay::Done"},
            {"kind":"workflow","node":"Pay::Main::Paid"}]},
        "lifecycle":{"initial_state":selector,"prefix":[
            super::raw_step(system,&attempt,&after_attempt),
            super::raw_step(system,&paid,&after_paid),
            super::raw_step(system,&not_triggered,&after_false),
            super::raw_step(system,&finish,&after_finish)],
            "bindings":[{"observation":2,"transition":0},
                {"observation":0,"transition":1},{"observation":1,"transition":1},
                {"observation":3,"transition":2},{"observation":4,"transition":3}],
            "horizon":{"observations":5,"checkpoint":4}}})
}

fn expected_inactive_projection(registrations: usize) -> Value {
    let instance = json!({"authority":"test/workflow","kind":"workflow-instance",
        "identity":[119,45,49]});
    let row = json!({"obligation":{"kind":"compensation","node":"Pay::Main::Paid","instance":instance},
        "verdict":"satisfied","basis":"observed","witness":[0],"attempt_outcomes":[]});
    json!({"disposition":"value","value":{"items":[{
        "request_index":0,"claim_name":"Pay",
        "recording":{"authority":"test","identity":"recording"},
        "obligations":vec![row;registrations],
        "instance_recovery":[{"instance":instance,"outcome":"untriggered"}]
    }]}})
}

#[test]
#[trace("FR-207-AC-5", "FR-895-AC-54", "FSpec-FR-737-AC-8")]
fn source_and_package_empty_origin_candidate_uses_actual_initial_selection() {
    let seen = Cell::new(0u8);
    with_fixture_routes(|route, ws, system, budget, cancel, _| {
        seen.set(
            seen.get()
                | match route {
                    "source" => 1,
                    "package" => 2,
                    _ => panic!("closed routes"),
                },
        );
        let root = crate::route::TestRoot::with_cancel(cancel);
        let (selector, initial) = system
            .try_initial(&mut root.exec())
            .expect("actual initial states")
            .into_iter()
            .enumerate()
            .next()
            .expect("actual initial selector");
        let native_instance = system
            .recording_instances(&initial)
            .next()
            .expect("actual Origin instance");
        assert_eq!(
            system.recording_recovery_summary(&initial, native_instance),
            Some("untriggered")
        );
        let recording = json!({"format":"filament.protocol-recording/1","protocol":"Pay",
            "identity":{"authority":"test","identity":"recording"},
            "execution_instance":{"authority":"test/workflow","kind":"workflow-instance","identity":[119,45,49]},
            "observations":[],"local_order":{"w":[]},"correlations":[],
            "closure":{"state":"closed","premises":[
                {"kind":"execution","node":"Pay::Done"}]},
            "lifecycle":{"initial_state":selector,"prefix":[],"bindings":[],
                "horizon":{"observations":0,"checkpoint":0}}});
        let selected =
            WorkflowInstanceKey::try_new("test/workflow".into(), b"w-1".to_vec()).unwrap();
        let assessed = recording_assessment_native(
            system,
            &serde_json::to_vec(&recording).unwrap(),
            &fsl_semantics::model::observation::DocumentRef {
                authority: "test".into(),
                identity: "recording".into(),
            },
            fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
                compensation_limits: &Default::default(),
                execution_instance: Some(&selected),
                workflow_bindings: None,
            },
            budget,
            &mut crate::route::TestRoot::with_cancel(cancel).exec(),
            NativeJoinLocus {
                source: NativeJoinLocusSource::PreparationOutput(0),
                form: "recording-empty-candidate-input",
            },
        )
        .unwrap_or_else(|error| panic!("{route}/empty: {error}"));
        let native = assessed.native_facts().expect("original native owner");
        assert!(native.evidence_refusal().is_none(), "{route}/empty");
        assert!(native.prefix_refusal().is_none(), "{route}/empty");
        assert!(native.owner_refusal().is_none(), "{route}/empty");
        let summaries = native
            .instance_recovery()
            .expect("genuine empty native scope");
        assert_eq!(summaries.len(), 1, "{route}/empty");
        assert_eq!(
            summaries[0].outcome,
            ConformanceRecoveryOutcome::Untriggered,
            "{route}/empty"
        );
        assert!(
            !assessed.obligations().iter().any(|row| matches!(
                row.obligation.kind.as_str(),
                "window" | "compensation" | "channel-premise"
            )),
            "{route}/empty"
        );
        let id = "V1-PROT-022-origin-empty";
        export_recording_input(
            route,
            ws,
            system,
            super::FixtureModel::Fill,
            &Path::new("/tmp/qsl4282-genuine-fixtures/corpus")
                .join(id)
                .join(route),
            &recording,
            &expected_inactive_projection(0),
            fsl_replay::ObservationIdentity {
                authority: "test/recording-claim".into(),
                identity: id.into(),
            },
        );
    });
    assert_eq!(
        seen.get(),
        3,
        "both original routes prepared actual empty origin"
    );
}

#[test]
#[trace("FR-207-AC-5", "FR-895-AC-54", "FR-895-AC-62", "FSpec-FR-737-AC-8")]
fn source_and_package_inactive_registration_candidates_close_actual_native_lifetimes() {
    for (source, id, expected_count) in [
        (super::PAY, "V1-PROT-020-equal-replay", 1),
        (super::PAY_TWO, "V1-PROT-020-two-definitions", 2),
    ] {
        let seen = Cell::new(0u8);
        super::with_fixture_routes_for(
            source,
            "Pay",
            super::FixtureModel::Fill,
            Some(("c", "s")),
            |route, ws, system, budget, cancel, _| {
                seen.set(
                    seen.get()
                        | match route {
                            "source" => 1,
                            "package" => 2,
                            _ => panic!("closed routes"),
                        },
                );
                let recording = inactive_replay_checkpoint(system);
                let selected =
                    WorkflowInstanceKey::try_new("test/workflow".into(), b"w-1".to_vec()).unwrap();
                let assessed = recording_assessment_native(
                    system,
                    &serde_json::to_vec(&recording).unwrap(),
                    &fsl_semantics::model::observation::DocumentRef {
                        authority: "test".into(),
                        identity: "recording".into(),
                    },
                    fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
                        compensation_limits: &Default::default(),
                        execution_instance: Some(&selected),
                        workflow_bindings: None,
                    },
                    budget,
                    &mut crate::route::TestRoot::with_cancel(cancel).exec(),
                    NativeJoinLocus {
                        source: NativeJoinLocusSource::PreparationOutput(0),
                        form: "recording-inactive-candidate-input",
                    },
                )
                .unwrap_or_else(|error| panic!("{route}/{id}: {error}"));
                let native = assessed.native_facts().expect("actual native prefix owner");
                assert!(native.evidence_refusal().is_none(), "{route}/{id}");
                assert!(native.prefix_refusal().is_none(), "{route}/{id}");
                assert!(native.owner_refusal().is_none(), "{route}/{id}");
                let summaries = native
                    .instance_recovery()
                    .expect("actual covered Finish closes scope");
                assert_eq!(summaries.len(), 1, "{route}/{id}");
                assert_eq!(
                    summaries[0].outcome,
                    ConformanceRecoveryOutcome::Untriggered,
                    "{route}/{id}"
                );
                let registrations = assessed
                    .obligations()
                    .iter()
                    .filter(|row| row.obligation.kind == "compensation")
                    .collect::<Vec<_>>();
                assert_eq!(registrations.len(), expected_count, "{route}/{id}");
                for registration in registrations {
                    assert_eq!(
                        registration.verdict,
                        RecordingVerdict::Satisfied,
                        "{route}/{id}"
                    );
                    assert_eq!(registration.witness, [0], "{route}/{id}");
                    assert_eq!(
                        registration.attempt_outcomes.as_deref(),
                        Some([].as_slice()),
                        "{route}/{id}"
                    );
                }
                export_recording_input(
                    route,
                    ws,
                    system,
                    super::FixtureModel::Fill,
                    &Path::new("/tmp/qsl4282-genuine-fixtures/corpus")
                        .join(id)
                        .join(route),
                    &recording,
                    &expected_inactive_projection(expected_count),
                    fsl_replay::ObservationIdentity {
                        authority: "test/recording-claim".into(),
                        identity: id.into(),
                    },
                );
            },
        );
        assert_eq!(
            seen.get(),
            3,
            "both original routes prepared inactive scope"
        );
    }
}

// The five authored candidate positions remain fixed. The authentic, formerly
// omitted forward attempt is appended at position five, before them in role order.
const AUTHORED_POSITION: [usize; 6] = [5, 0, 3, 4, 1, 2];

fn authored_recovery_positions(mut recording: Value) -> Value {
    let original = std::mem::take(recording["observations"].as_array_mut().unwrap());
    assert_eq!(original.len(), AUTHORED_POSITION.len());
    let mut reordered = vec![Value::Null; original.len()];
    for (observation, position) in original.into_iter().zip(AUTHORED_POSITION) {
        reordered[position] = observation;
    }
    recording["observations"] = Value::Array(reordered);
    recording["local_order"]["w"] = json!(AUTHORED_POSITION);
    for binding in recording["lifecycle"]["bindings"].as_array_mut().unwrap() {
        let original = usize::try_from(binding["observation"].as_u64().unwrap()).unwrap();
        binding["observation"] = json!(AUTHORED_POSITION[original]);
    }
    recording["observations"][4]["evidence"]["trigger"] = json!(3);
    recording["closure"] = json!({"state":"closed","premises":[
        {"kind":"execution","node":"Pay::Done"},
        {"kind":"workflow","node":"Pay::Main::Paid"}
    ]});
    recording
}

fn authored_retry_positions(mut recording: Value) -> Value {
    const POSITIONS: [usize; 7] = [7, 0, 5, 6, 1, 2, 4];
    let original = std::mem::take(recording["observations"].as_array_mut().unwrap());
    assert_eq!(original.len(), POSITIONS.len());
    let mut observations = vec![Value::Null; 8];
    for (observation, position) in original.into_iter().zip(POSITIONS) {
        observations[position] = observation;
    }
    observations[3] = observations[2].clone();
    observations[6]["evidence"]["trigger"] = json!(5);
    recording["observations"] = Value::Array(observations);
    recording["local_order"]["w"] = json!([7, 0, 5, 6, 1, 2, 3, 4]);
    let bindings = recording["lifecycle"]["bindings"].as_array_mut().unwrap();
    for binding in bindings.iter_mut() {
        let original = usize::try_from(binding["observation"].as_u64().unwrap()).unwrap();
        binding["observation"] = json!(POSITIONS[original]);
    }
    let actual_retry = bindings
        .iter()
        .find(|binding| binding["observation"] == json!(2))
        .unwrap()
        .clone();
    let mut alias = actual_retry;
    alias["observation"] = json!(3);
    bindings.push(alias);
    recording["lifecycle"]["horizon"]["observations"] = json!(8);
    recording["closure"] = json!({"state":"closed","premises":[
        {"kind":"execution","node":"Pay::Done"},
        {"kind":"workflow","node":"Pay::Main::Paid"}]});
    recording
}

fn expected_retry_projection() -> Value {
    let instance =
        json!({"authority":"test/workflow","kind":"workflow-instance","identity":[119,45,49]});
    json!({"disposition":"value","value":{"items":[{
        "request_index":0,"claim_name":"Pay","recording":{"authority":"test","identity":"recording"},
        "obligations":[
            {"obligation":{"kind":"window","node":"Pay::Main::Paid","instance":instance},"verdict":"satisfied","basis":"observed","witness":[1]},
            {"obligation":{"kind":"window","node":"Pay::Main::Paid","instance":instance},"verdict":"satisfied","basis":"observed","witness":[2]},
            {"obligation":{"kind":"compensation","node":"Pay::Main::Paid","instance":instance},"verdict":"satisfied","basis":"observed","witness":[0,1,2,4],
                "attempt_outcomes":[{"observation":1,"outcome":"failed"},{"observation":2,"outcome":"successful"}]}
        ],"instance_recovery":[{"instance":instance,"outcome":"recovered"}]
    }]}})
}

fn authored_pending_attempt(mut recording: Value) -> Value {
    const POSITIONS: [usize; 5] = [4, 0, 2, 3, 1];
    recording["observations"]
        .as_array_mut()
        .unwrap()
        .truncate(5);
    recording["lifecycle"]["prefix"]
        .as_array_mut()
        .unwrap()
        .truncate(4);
    recording["lifecycle"]["bindings"]
        .as_array_mut()
        .unwrap()
        .retain(|binding| binding["transition"].as_u64().unwrap() < 4);
    let original = std::mem::take(recording["observations"].as_array_mut().unwrap());
    let mut observations = vec![Value::Null; 5];
    for (observation, position) in original.into_iter().zip(POSITIONS) {
        observations[position] = observation;
    }
    observations[3]["evidence"]["trigger"] = json!(2);
    recording["observations"] = Value::Array(observations);
    recording["local_order"]["w"] = json!(POSITIONS);
    for binding in recording["lifecycle"]["bindings"].as_array_mut().unwrap() {
        let original = usize::try_from(binding["observation"].as_u64().unwrap()).unwrap();
        binding["observation"] = json!(POSITIONS[original]);
    }
    recording["lifecycle"]["horizon"] = json!({"observations":5,"checkpoint":4});
    recording["closure"] = json!({"state":"closed","premises":[
        {"kind":"execution","node":"Pay::Done"},{"kind":"workflow","node":"Pay::Main::Paid"}]});
    recording
}

fn expected_pending_projection() -> Value {
    let instance =
        json!({"authority":"test/workflow","kind":"workflow-instance","identity":[119,45,49]});
    json!({"disposition":"value","value":{"items":[{
        "request_index":0,"claim_name":"Pay","recording":{"authority":"test","identity":"recording"},
        "obligations":[
            {"obligation":{"kind":"window","node":"Pay::Main::Paid","instance":instance},"verdict":"satisfied","basis":"observed","witness":[1]},
            {"obligation":{"kind":"compensation","node":"Pay::Main::Paid","instance":instance},"verdict":"violated","cause":"missing","basis":"observed","witness":[0,1],
                "attempt_outcomes":[{"observation":1,"outcome":"successful"}]}
        ],"instance_recovery":[{"instance":instance,"outcome":"pending"}]
    }]}})
}

#[test]
#[trace("FR-207-AC-5", "FR-895-AC-54", "FSpec-FR-737-AC-8")]
fn source_and_package_pending_candidate_keeps_real_successful_attempt_and_live_thread() {
    let seen = Cell::new(0u8);
    with_fixture_routes(|route, ws, system, budget, cancel, definition| {
        seen.set(
            seen.get()
                | match route {
                    "source" => 1,
                    "package" => 2,
                    _ => panic!("closed routes"),
                },
        );
        let recording = authored_pending_attempt(authored_checkpoint(
            system,
            budget,
            cancel,
            definition,
            FinalCheckpoint::Recovered,
        ));
        let steps = recording["lifecycle"]["prefix"]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
            .map(|(index, step)| {
                fsl_replay::read_protocol_step(step, &format!("/lifecycle/prefix/{index}")).unwrap()
            })
            .collect::<Vec<_>>();
        let selector =
            usize::try_from(recording["lifecycle"]["initial_state"].as_u64().unwrap()).unwrap();
        fsl_engine_protocol::protocol_analysis::with_producer_native_protocol_prefix(
            system,
            budget,
            selector,
            &steps,
            &mut crate::route::TestRoot::with_cancel(cancel).exec(),
            |prefix| {
                let state = prefix.checkpoint(4).unwrap();
                let instance = system.recording_instances(state).next().unwrap();
                let registrations = system
                    .recording_registrations(state, instance)
                    .unwrap()
                    .collect::<Result<Vec<_>, _>>()
                    .unwrap();
                assert_eq!(registrations.len(), 1, "{route}/pending");
                assert_eq!(
                    registrations[0].status(),
                    super::Status::Activated,
                    "{route}/pending"
                );
                assert_eq!(
                    registrations[0].live_compensation_threads().count(),
                    1,
                    "{route}/pending"
                );
            },
        )
        .unwrap();
        let selected =
            WorkflowInstanceKey::try_new("test/workflow".into(), b"w-1".to_vec()).unwrap();
        let assessed = recording_assessment_native(
            system,
            &serde_json::to_vec(&recording).unwrap(),
            &fsl_semantics::model::observation::DocumentRef {
                authority: "test".into(),
                identity: "recording".into(),
            },
            fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
                compensation_limits: &Default::default(),
                execution_instance: Some(&selected),
                workflow_bindings: None,
            },
            budget,
            &mut crate::route::TestRoot::with_cancel(cancel).exec(),
            NativeJoinLocus {
                source: NativeJoinLocusSource::PreparationOutput(0),
                form: "recording-pending-candidate-input",
            },
        )
        .unwrap_or_else(|error| panic!("{route}/pending: {error}"));
        let native = assessed.native_facts().unwrap();
        assert!(native.evidence_refusal().is_none(), "{route}/pending");
        assert!(native.prefix_refusal().is_none(), "{route}/pending");
        assert!(native.owner_refusal().is_none(), "{route}/pending");
        assert_eq!(
            native
                .instance_recovery()
                .expect("real live thread coverage")[0]
                .outcome,
            ConformanceRecoveryOutcome::Pending,
            "{route}/pending"
        );
        let row = assessed
            .obligations()
            .iter()
            .find(|row| row.obligation.kind == "compensation")
            .unwrap();
        assert_eq!(row.witness, [0, 1], "{route}/pending");
        let attempts = row.attempt_outcomes.as_deref().unwrap();
        assert_eq!(attempts.len(), 1, "{route}/pending");
        assert_eq!(
            (attempts[0].observation, attempts[0].outcome.as_str()),
            (1, "successful"),
            "{route}/pending"
        );
        let id = "V1-PROT-022-explicit-pending";
        export_recording_input(
            route,
            ws,
            system,
            super::FixtureModel::Fill,
            &Path::new("/tmp/qsl4282-genuine-fixtures/corpus")
                .join(id)
                .join(route),
            &recording,
            &expected_pending_projection(),
            fsl_replay::ObservationIdentity {
                authority: "test/recording-claim".into(),
                identity: id.into(),
            },
        );
    });
    assert_eq!(seen.get(), 3, "both routes keep an actual live thread");
}

#[test]
#[trace("FR-207-AC-5", "FR-895-AC-54", "FR-895-AC-62", "FSpec-FR-737-AC-8")]
fn source_and_package_retry_candidate_preserves_distinct_outcomes_and_replay_indices() {
    let seen = Cell::new(0u8);
    with_fixture_routes(|route, ws, system, budget, cancel, definition| {
        seen.set(
            seen.get()
                | match route {
                    "source" => 1,
                    "package" => 2,
                    _ => panic!("closed routes"),
                },
        );
        let mut recording = authored_retry_positions(super::authored_retry_checkpoint(
            system, budget, cancel, definition,
        ));
        append_finish(system, budget, cancel, &mut recording, "recovered");
        let selected =
            WorkflowInstanceKey::try_new("test/workflow".into(), b"w-1".to_vec()).unwrap();
        let assessed = recording_assessment_native(
            system,
            &serde_json::to_vec(&recording).unwrap(),
            &fsl_semantics::model::observation::DocumentRef {
                authority: "test".into(),
                identity: "recording".into(),
            },
            fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
                compensation_limits: &Default::default(),
                execution_instance: Some(&selected),
                workflow_bindings: None,
            },
            budget,
            &mut crate::route::TestRoot::with_cancel(cancel).exec(),
            NativeJoinLocus {
                source: NativeJoinLocusSource::PreparationOutput(0),
                form: "recording-retry-candidate-input",
            },
        )
        .unwrap_or_else(|error| panic!("{route}/retry: {error}"));
        let native = assessed.native_facts().expect("original native owner");
        assert!(native.evidence_refusal().is_none(), "{route}/retry");
        assert!(native.prefix_refusal().is_none(), "{route}/retry");
        assert!(native.owner_refusal().is_none(), "{route}/retry");
        assert_eq!(
            native.instance_recovery().expect("covered lifetime")[0].outcome,
            ConformanceRecoveryOutcome::Recovered,
            "{route}/retry"
        );
        let row = assessed
            .obligations()
            .iter()
            .find(|row| row.obligation.kind == "compensation")
            .unwrap();
        assert_eq!(row.witness, [0, 1, 2, 4], "{route}/retry");
        let attempts = row.attempt_outcomes.as_deref().unwrap();
        assert_eq!(attempts.len(), 2, "{route}/retry");
        assert_eq!(
            (attempts[0].observation, attempts[0].outcome.as_str()),
            (1, "failed"),
            "{route}/retry"
        );
        assert_eq!(
            (attempts[1].observation, attempts[1].outcome.as_str()),
            (2, "successful"),
            "{route}/retry"
        );
        let id = "V1-PROT-021-retained-retry-labels";
        export_recording_input(
            route,
            ws,
            system,
            super::FixtureModel::Fill,
            &Path::new("/tmp/qsl4282-genuine-fixtures/corpus")
                .join(id)
                .join(route),
            &recording,
            &expected_retry_projection(),
            fsl_replay::ObservationIdentity {
                authority: "test/recording-claim".into(),
                identity: id.into(),
            },
        );
    });
    assert_eq!(
        seen.get(),
        3,
        "both original routes prepared retry candidate"
    );
}

/// Authored from the declared [0,10] interval, reading one, observed recovery,
/// and original effect/attempt/recovery positions; no candidate result is read.
fn expected_recovery_projection(outcome: &str) -> Value {
    let instance = json!({"authority":"test/workflow","kind":"workflow-instance",
        "identity":[119,45,49]});
    json!({"disposition":"value","value":{"items":[{
        "request_index":0,
        "claim_name":"Pay",
        "recording":{"authority":"test","identity":"recording"},
        "obligations":[
            {"obligation":{"kind":"window","node":"Pay::Main::Paid","instance":instance},
                "verdict":"satisfied","basis":"observed","witness":[1]},
            {"obligation":{"kind":"compensation","node":"Pay::Main::Paid","instance":instance},
                "verdict":"satisfied","basis":"observed","witness":[0,1,2],
                "attempt_outcomes":[{"observation":1,"outcome":"successful"}]}
        ],
        "instance_recovery":[{"instance":instance,"outcome":outcome}]
    }]}})
}

fn expected_mixed_projection(mode: super::MixedCheckpoint) -> Value {
    let instance = json!({"authority":"test/workflow","kind":"workflow-instance",
        "identity":[119,45,49]});
    let (attempt_a, attempt_b, outcome) = match mode {
        super::MixedCheckpoint::PartiallyRecovered => (7, 8, "partially-recovered"),
        super::MixedCheckpoint::PendingPrecedence => (8, 9, "pending"),
    };
    let window = |observation| {
        json!({
            "obligation":{"kind":"window","node":"Pay::Main::Paid","instance":instance},
            "verdict":"satisfied","basis":"observed","witness":[observation]
        })
    };
    let registration = |recovery, attempt| {
        json!({
            "obligation":{"kind":"compensation","node":"Pay::Main::Paid","instance":instance},
            "verdict":"satisfied","basis":"observed","witness":[0,recovery,attempt],
            "attempt_outcomes":[{"observation":attempt,"outcome":"failed"}]
        })
    };
    let mut obligations = vec![
        window(attempt_a),
        window(attempt_b),
        registration(1, attempt_a),
        registration(4, attempt_b),
    ];
    if matches!(mode, super::MixedCheckpoint::PendingPrecedence) {
        obligations.push(json!({
            "obligation":{"kind":"compensation","node":"Pay::Main::Paid","instance":instance},
            "verdict":"violated","cause":"missing","basis":"observed","witness":[0],
            "attempt_outcomes":[]
        }));
    }
    json!({"disposition":"value","value":{"items":[{
        "request_index":0,"claim_name":"Pay",
        "recording":{"authority":"test","identity":"recording"},
        "obligations":obligations,
        "instance_recovery":[{"instance":instance,"outcome":outcome}]
    }]}})
}

#[test]
#[trace("FR-207-AC-5", "FR-895-AC-54", "FSpec-FR-737-AC-8")]
fn source_and_package_mixed_candidates_prepare_complete_independent_oracles() {
    for (source, id, mode, expected) in [
        (
            super::PAY_TWO,
            "V1-PROT-022-partially-recovered",
            super::MixedCheckpoint::PartiallyRecovered,
            ConformanceRecoveryOutcome::PartiallyRecovered,
        ),
        (
            super::PAY_THREE,
            "V1-PROT-022-pending-precedence",
            super::MixedCheckpoint::PendingPrecedence,
            ConformanceRecoveryOutcome::Pending,
        ),
    ] {
        let seen = Cell::new(0u8);
        super::with_fixture_routes_for(
            source,
            "Pay",
            super::FixtureModel::Fill,
            Some(("c", "s")),
            |route, ws, system, budget, cancel, definitions| {
                seen.set(
                    seen.get()
                        | match route {
                            "source" => 1,
                            "package" => 2,
                            _ => panic!("the fixture routes are closed"),
                        },
                );
                let recording =
                    super::authored_mixed_checkpoint(system, budget, cancel, definitions, mode);
                let selected =
                    WorkflowInstanceKey::try_new("test/workflow".into(), b"w-1".to_vec()).unwrap();
                let assessed = recording_assessment_native(
                    system,
                    &serde_json::to_vec(&recording).unwrap(),
                    &fsl_semantics::model::observation::DocumentRef {
                        authority: "test".into(),
                        identity: "recording".into(),
                    },
                    fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
                        compensation_limits: &Default::default(),
                        execution_instance: Some(&selected),
                        workflow_bindings: None,
                    },
                    budget,
                    &mut crate::route::TestRoot::with_cancel(cancel).exec(),
                    NativeJoinLocus {
                        source: NativeJoinLocusSource::PreparationOutput(0),
                        form: "recording-mixed-candidate-input",
                    },
                )
                .unwrap_or_else(|error| panic!("{route}/{id}: {error}"));
                let native = assessed.native_facts().expect("actual native owner");
                assert!(native.evidence_refusal().is_none(), "{route}/{id}");
                assert!(native.prefix_refusal().is_none(), "{route}/{id}");
                assert!(native.owner_refusal().is_none(), "{route}/{id}");
                let summaries = native.instance_recovery().expect("full original coverage");
                assert_eq!(summaries.len(), 1, "{route}/{id}");
                assert_eq!(summaries[0].instance, selected, "{route}/{id}");
                assert_eq!(summaries[0].outcome, expected, "{route}/{id}");
                export_recording_input(
                    route,
                    ws,
                    system,
                    super::FixtureModel::Fill,
                    &Path::new("/tmp/qsl4282-genuine-fixtures/corpus")
                        .join(id)
                        .join(route),
                    &recording,
                    &expected_mixed_projection(mode),
                    fsl_replay::ObservationIdentity {
                        authority: "test/recording-claim".into(),
                        identity: id.into(),
                    },
                );
            },
        );
        assert_eq!(seen.get(), 3, "both original routes are required");
    }
}

#[test]
#[trace("FR-207-AC-5", "FR-895-AC-54", "FSpec-FR-737-AC-8")]
fn source_and_package_recovery_candidates_preserve_authored_indices_and_real_prefixes() {
    let seen = Cell::new(0u8);
    with_fixture_routes(|route, ws, system, budget, cancel, definition| {
        seen.set(
            seen.get()
                | match route {
                    "source" => 1,
                    "package" => 2,
                    _ => panic!("the compiler fixture has exactly the source and package routes"),
                },
        );
        for (id, checkpoint, native_outcome, spelling) in [
            (
                "V1-PROT-022-recovered",
                FinalCheckpoint::Recovered,
                ConformanceRecoveryOutcome::Recovered,
                "recovered",
            ),
            (
                "V1-PROT-022-unrecovered",
                FinalCheckpoint::Unrecovered,
                ConformanceRecoveryOutcome::Unrecovered,
                "unrecovered",
            ),
        ] {
            let mut recording = authored_recovery_positions(authored_checkpoint(
                system, budget, cancel, definition, checkpoint,
            ));
            if matches!(checkpoint, FinalCheckpoint::Recovered) {
                append_finish(system, budget, cancel, &mut recording, spelling);
            }
            let selected =
                WorkflowInstanceKey::try_new("test/workflow".into(), b"w-1".to_vec()).unwrap();
            let assessed = recording_assessment_native(
                system,
                &serde_json::to_vec(&recording).unwrap(),
                &fsl_semantics::model::observation::DocumentRef {
                    authority: "test".into(),
                    identity: "recording".into(),
                },
                fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
                    compensation_limits: &Default::default(),
                    execution_instance: Some(&selected),
                    workflow_bindings: None,
                },
                budget,
                &mut crate::route::TestRoot::with_cancel(cancel).exec(),
                NativeJoinLocus {
                    source: NativeJoinLocusSource::PreparationOutput(0),
                    form: "recording-candidate-input",
                },
            )
            .unwrap_or_else(|error| panic!("{route}/{id}: raw admission: {error}"));
            let native = assessed
                .native_facts()
                .expect("original native prefix owner");
            assert!(native.evidence_refusal().is_none(), "{route}/{id}");
            assert!(native.prefix_refusal().is_none(), "{route}/{id}");
            assert!(native.owner_refusal().is_none(), "{route}/{id}");
            let summaries = native
                .instance_recovery()
                .expect("complete actual coverage");
            assert_eq!(summaries.len(), 1, "{route}/{id}");
            assert_eq!(summaries[0].instance, selected, "{route}/{id}");
            assert_eq!(summaries[0].outcome, native_outcome, "{route}/{id}");
            let row = assessed
                .obligations()
                .iter()
                .find(|row| row.obligation.kind == "compensation")
                .expect("original Refund row");
            assert_eq!(row.verdict, RecordingVerdict::Satisfied, "{route}/{id}");
            assert_eq!(row.witness, [0, 1, 2], "{route}/{id}");
            let attempts = row.attempt_outcomes.as_deref().unwrap();
            assert_eq!(attempts.len(), 1, "{route}/{id}");
            assert_eq!(attempts[0].observation, 1, "{route}/{id}");
            assert_eq!(attempts[0].outcome, "successful", "{route}/{id}");
            export_recording_input(
                route,
                ws,
                system,
                super::FixtureModel::Fill,
                &Path::new("/tmp/qsl4282-genuine-fixtures/corpus")
                    .join(id)
                    .join(route),
                &recording,
                &expected_recovery_projection(spelling),
                fsl_replay::ObservationIdentity {
                    authority: "test/recording-claim".into(),
                    identity: id.into(),
                },
            );
        }
    });
    assert_eq!(
        seen.get(),
        3,
        "both original routes prepared their candidate inputs"
    );
}
