// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-895: replay-mode reading and obligation assessment of protocol recordings.

use crate::fill::CellStarts as _;
use crate::recording_fixture::origin::{FinalCheckpoint, PAY};
use fsl_analyze::protocol_analysis::recording::{
    assess_recording, RecordingAssessment, RecordingFact, RecordingGlobalResult, RecordingVerdict,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::order_protocol;

pub(crate) mod package;

fn assert_json_parity(left: &serde_json::Value, right: &serde_json::Value) {
    assert_eq!(left, right, "recording JSON fields differ");
}

fn assert_assessment_parity(left: &RecordingAssessment, right: &RecordingAssessment) {
    assert_eq!(left.obligations().len(), right.obligations().len());
    for (left, right) in left.obligations().iter().zip(right.obligations()) {
        assert_eq!(left.obligation, right.obligation);
        assert_eq!(left.verdict, right.verdict);
        assert_eq!(left.cause, right.cause);
        assert_eq!(left.witness.as_slice(), right.witness.as_slice());
        match (&left.attempt_outcomes, &right.attempt_outcomes) {
            (Some(left), Some(right)) => {
                assert_eq!(left.len(), right.len());
                for (left, right) in left.iter().zip(right) {
                    assert_eq!(left.observation, right.observation);
                    assert_eq!(left.outcome, right.outcome);
                }
            }
            (None, None) => {}
            _ => panic!("attempt outcome parity"),
        }
        assert_eq!(left.violations.as_slice(), right.violations.as_slice());
        assert_eq!(left.awaiting.as_slice(), right.awaiting.as_slice());
    }
    assert_eq!(left.closure().state, right.closure().state);
    assert_eq!(left.closure().producer, right.closure().producer);
    assert_eq!(
        left.closure().premises.len(),
        right.closure().premises.len()
    );
    for (left, right) in left
        .closure()
        .premises
        .iter()
        .zip(&right.closure().premises)
    {
        assert_eq!(left.kind, right.kind);
        assert_eq!(left.instance, right.instance);
        assert_eq!(left.node, right.node);
        assert_eq!(left.role_instance, right.role_instance);
    }
    assert_eq!(left.facts().len(), right.facts().len());
    for (left, right) in left.facts().iter().zip(right.facts()) {
        use fsl_analyze::protocol_analysis::recording::RecordingFact;
        match (left, right) {
            (
                RecordingFact::AttemptOutcome {
                    attempt: la,
                    registration: lr,
                    retry_of: lretry,
                    outcome: lo,
                    observation: li,
                },
                RecordingFact::AttemptOutcome {
                    attempt: ra,
                    registration: rr,
                    retry_of: rretry,
                    outcome: ro,
                    observation: ri,
                },
            ) => {
                assert_json_parity(la, ra);
                match (lr, rr) {
                    (Some(l), Some(r)) => assert_json_parity(l, r),
                    (None, None) => {}
                    _ => panic!("registration parity"),
                }
                match (lretry, rretry) {
                    (Some(l), Some(r)) => assert_json_parity(l, r),
                    (None, None) => {}
                    _ => panic!("retry parity"),
                }
                assert_eq!(lo, ro);
                assert_eq!(li, ri);
            }
            (
                RecordingFact::Recovery {
                    registration: l,
                    outcome: lo,
                    observation: li,
                },
                RecordingFact::Recovery {
                    registration: r,
                    outcome: ro,
                    observation: ri,
                },
            ) => {
                assert_json_parity(l, r);
                assert_eq!(lo, ro);
                assert_eq!(li, ri);
            }
            (
                RecordingFact::DuplicateBusinessEffect {
                    registration: lr,
                    occurrence: lo,
                    business_effect_keys: lk,
                    observations: li,
                    value: lv,
                },
                RecordingFact::DuplicateBusinessEffect {
                    registration: rr,
                    occurrence: ro,
                    business_effect_keys: rk,
                    observations: ri,
                    value: rv,
                },
            ) => {
                assert_eq!(li, ri);
                match (lr, rr) {
                    (Some(l), Some(r)) => assert_json_parity(l, r),
                    (None, None) => {}
                    _ => panic!("registration parity"),
                }
                assert_eq!(lo.instance, ro.instance);
                assert_eq!(lo.node, ro.node);
                assert_json_parity(&lo.path, &ro.path);
                assert_eq!(lo.ordinal, ro.ordinal);
                assert_eq!(lk.len(), rk.len());
                for (l, r) in lk.iter().zip(rk) {
                    assert_json_parity(l, r);
                }
                assert_eq!(lv, rv);
            }
            (
                RecordingFact::ReplayedObservation {
                    subject_kind: ls,
                    identity: li,
                    occurrence: lo,
                    observations: ln,
                },
                RecordingFact::ReplayedObservation {
                    subject_kind: rs,
                    identity: ri,
                    occurrence: ro,
                    observations: rn,
                },
            ) => {
                assert_eq!(ls, rs);
                assert_json_parity(li, ri);
                assert_eq!(lo.instance, ro.instance);
                assert_eq!(lo.node, ro.node);
                assert_json_parity(&lo.path, &ro.path);
                assert_eq!(lo.ordinal, ro.ordinal);
                assert_eq!(ln, rn);
            }
            (
                RecordingFact::DuplicateDelivery {
                    channel: lc,
                    message: lm,
                    delivery_keys: lk,
                    value: lv,
                },
                RecordingFact::DuplicateDelivery {
                    channel: rc,
                    message: rm,
                    delivery_keys: rk,
                    value: rv,
                },
            ) => {
                assert_eq!(lc, rc);
                assert_json_parity(lm, rm);
                assert_eq!(lk.len(), rk.len());
                for (l, r) in lk.iter().zip(rk) {
                    assert_json_parity(l, r);
                }
                assert_eq!(lv, rv);
            }
            _ => panic!("recording fact variant parity"),
        }
    }
    assert_eq!(left.global().label, right.global().label);
    assert_eq!(left.global().basis, right.global().basis);
    assert_eq!(left.global().complete, right.global().complete);
    assert_eq!(left.global().cause, right.global().cause);
    assert_eq!(left.trace_position(), right.trace_position());
    match (left.native_facts(), right.native_facts()) {
        (Some(left), Some(right)) => {
            assert_eq!(left.evidence_refusal(), right.evidence_refusal());
            assert_eq!(left.prefix_refusal(), right.prefix_refusal());
            assert_eq!(left.stopped(), right.stopped());
            assert_eq!(left.owner_refusal(), right.owner_refusal());
            match (left.instance_recovery(), right.instance_recovery()) {
                (Some(left), Some(right)) => {
                    assert_eq!(left.len(), right.len());
                    for (left, right) in left.iter().zip(right) {
                        assert_eq!(left.instance, right.instance);
                        assert_eq!(left.outcome, right.outcome);
                    }
                }
                (None, None) => {}
                _ => panic!("native recovery parity"),
            }
        }
        (None, None) => {}
        _ => panic!("native facts parity"),
    }
}

pub(crate) fn workflow_key() -> fsl_foundation::WorkflowInstanceKey {
    fsl_foundation::WorkflowInstanceKey::try_new("recording-test".into(), vec![0, 255, 128])
        .unwrap()
}

fn second_workflow_key() -> fsl_foundation::WorkflowInstanceKey {
    fsl_foundation::WorkflowInstanceKey::try_new("recording-test".into(), vec![0, 255, 129])
        .unwrap()
}

#[test]
#[trace("FSpec-FR-520-AC-22")]
fn origin_recording_requires_selection_and_inherits_the_exact_header_key() {
    let package = protocol();
    let mut run = duplicate_delivery_recording();
    for observation in run["observations"].as_array_mut().unwrap() {
        observation.as_object_mut().unwrap().remove("instance");
    }
    let missing = assess_recording(
        &package,
        run.to_string().as_bytes(),
        None,
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap_err();
    assert!(missing.is_selection());
    assert_eq!(missing.pointer(), Some("/execution_instance"));
    let assessment = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    assert!(assessment
        .obligations()
        .iter()
        .any(|row| { row.obligation.instance.as_ref() == Some(&workflow_key()) }));
    let wrong_header = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&second_workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap_err();
    assert!(!wrong_header.is_selection());
    assert_eq!(wrong_header.pointer(), Some("/execution_instance/identity"));
    run["observations"][1]["instance"] = json!(second_workflow_key());
    let wrong_observation = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap_err();
    assert!(!wrong_observation.is_selection());
    assert_eq!(
        wrong_observation.pointer(),
        Some("/observations/1/instance")
    );
}

#[test]
#[trace("FSpec-FR-520-AC-22")]
fn origin_empty_recording_still_requires_selection_and_closure_omits_instance() {
    let package = protocol();
    let mut run = recording(json!([]), json!({}), "closed");
    run["correlations"] = json!([]);
    let refusal = assess_recording(
        &package,
        run.to_string().as_bytes(),
        None,
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap_err();
    assert!(refusal.is_selection());
    assert_eq!(refusal.pointer(), Some("/execution_instance"));
    run["closure"]["premises"][0]["instance"] = json!(workflow_key());
    let refusal = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap_err();
    assert!(!refusal.is_selection());
    assert_eq!(refusal.pointer(), Some("/closure/premises/0/instance"));
}

#[test]
#[trace("FSpec-FR-520-AC-23")]
fn incremental_workflow_selection_keeps_original_indices_and_awaits_future_observations() -> Result<(), filament_exact::Stop> {
    use fsl_analyze::protocol_analysis::recording::recording_assessment_native_prefixes;
    use fsl_analyze::protocol_analysis::recording_workflow_bindings::RecordingWorkflowBindings;
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_eval::simulation::protocol::{ProtocolSystem, Sc, StepKind};
    use fsl_eval::simulation::{SubjectSystem, TransitionSystem};
    use std::sync::{Arc, Mutex};

    let package = crate::litmus::package_called(
        "analysis-unit",
        &order_protocol(true).replace("on origin", "on each (trigger: M::Cell)"),
    );
    let mut run = json!({
        "format":"filament.protocol-recording/1", "protocol":"Flow",
        "observations":[
            {"kind":"receive", "node":"Flow::Main::Got", "role":"Seller", "instance":workflow_key(),
             "keys":{"message":"m", "delivery":"d"}, "record":{"ok":true}},
            {"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer", "instance":workflow_key(),
             "keys":{"message":"m", "delivery":"d"}, "record":{"ok":true}}
        ],
        "local_order":{"Buyer":[1], "Seller":[0]}, "correlations":[{"send":1,"receive":0}],
        "closure":{"state":"open","premises":[]}
    });
    let documents = crate::litmus::Documents::new();
    let mut subject = documents.subject(&package, "Flow", &[]);
    subject.roles = ["Buyer", "Seller"]
        .into_iter()
        .map(|role| fsl_eval::model_subject::RoleBinding {
            role: role.to_owned(),
            model: crate::litmus::PACKAGE.to_owned(),
        })
        .collect();
    let cancel = filament_exact::Cancel::new();
    let owner = crate::route::TestRoot::with_cancel(&cancel);
    let owner_exec = owner.exec();
    let native_budget = fsl_package::V2ReadLimits::fixture()
        .native_join_budget(fsl_replay_base::test_support::fixture_bounds())
        .with_execution(owner_exec.bounds(), owner_exec.builder());
    let budget = (
        Arc::new(Mutex::new(native_budget)),
        filament_semantic_value::identity_limits::IdentityLimits {
            input_bytes: 8_000_000,
        },
    );
    subject.model.simulation.input = subject
        .model
        .simulation
        .input
        .clone()
        .with_reference_budget(Arc::clone(&budget.0), budget.1);
    let root = crate::route::TestRoot::with_cancel(&cancel);
    let mut exec = root.exec();
    let model = match ModelSystem::new(subject.model.simulation.clone(), &mut exec) {
        Ok(model) => model,
        Err(fsl_semantics::model::observation::AdmissionFailure::Stopped(stop)) => {
            return Err(stop);
        }
        Err(refusal) => panic!("genuine selected model refusal: {refusal:?}"),
    };
    let system = match ProtocolSystem::new(model, &subject, Sc, &mut exec) {
        Ok(system) => system.with_identity_limits(budget.1),
        Err(fsl_eval::simulation::protocol::ProtocolRefusal::InitialStop(failure)) => {
            let detail = format!("{failure:?}");
            if let Some(stop) = failure.kernel {
                return Err(*stop);
            }
            panic!("genuine on-each protocol refusal: {detail}");
        }
        Err(refusal) => panic!("genuine on-each protocol refusal: {refusal:?}"),
    };
    let initial_states = match system.try_initial(&mut exec) {
        Ok(states) => states,
        Err(fsl_eval::simulation::protocol::ProtocolRefusal::InitialStop(failure)) => {
            let detail = format!("{failure:?}");
            if let Some(stop) = failure.kernel {
                return Err(*stop);
            }
            panic!("genuine initial state refusal: {detail}");
        }
        Err(refusal) => panic!("genuine initial state refusal: {refusal:?}"),
    };
    let (initial_selector, initial) = initial_states
        .into_iter()
        .enumerate()
        .next()
        .expect("the genuine protocol has an initial state");
    let initial_expansion = match system.successors(&initial, &mut exec) {
        Ok(expansion) => expansion,
        Err(failure) => {
            let detail = format!("{failure:?}");
            match failure.kernel {
                Some(stop) => return Err(*stop),
                None => panic!("the initial state expands: {detail}"),
            }
        }
    };
    let (activation, mut state) = initial_expansion
        .successors
        .into_iter()
        .find(|(step, _)| step.kind() == StepKind::Activate)
        .expect("the checked trigger enables a real activation");
    let native_instance = activation
        .started_instance()
        .expect("actual started instance");
    let mut prefix = Vec::new();
    let activation_index = prefix.len();
    let activation_step = match crate::recording_fixture::native_prefix_step(
        &system,
        &activation,
        &state,
    ) {
        Ok(Some(step)) => step,
        Ok(None) | Err(fsl_eval::simulation::StateKeyError::Encoding(_)) => {
            panic!("the real activation step has a wire form")
        }
        Err(fsl_eval::simulation::StateKeyError::Stopped(stop)) => return Err(stop),
    };
    prefix.push(activation_step);
    let mut native_bindings = Vec::new();
    for (original, kind) in [(1, StepKind::Send), (0, StepKind::Receive)] {
        let observation = &run["observations"][original];
        let expansion = match system.successors(&state, &mut exec) {
            Ok(expansion) => expansion,
            Err(failure) => {
                let detail = format!("{failure:?}");
                match failure.kernel {
                    Some(stop) => return Err(*stop),
                    None => panic!("the current protocol state expands: {detail}"),
                }
            }
        };
        let mut selected = None;
        for (transition, next) in expansion.successors {
            let step = match crate::recording_fixture::native_prefix_step(
                &system,
                &transition,
                &next,
            ) {
                Ok(Some(step)) => step,
                Ok(None) | Err(fsl_eval::simulation::StateKeyError::Encoding(_)) => continue,
                Err(fsl_eval::simulation::StateKeyError::Stopped(stop)) => return Err(stop),
            };
            if transition
                .thread()
                .is_some_and(|thread| thread.instance == native_instance)
                && crate::recording_fixture::observation_matches(
                    &transition,
                    observation["node"].as_str().unwrap(),
                    observation["role"].as_str().unwrap(),
                    &[kind],
                    None,
                )
                && crate::recording_fixture::record_agrees(
                    &step,
                    observation["kind"].as_str().unwrap(),
                    observation,
                )
            {
                selected = Some((next, step));
                break;
            }
        }
        let (next, step) = selected
            .expect("the authored row matches a real enabled action of the activated instance");
        native_bindings.push(json!({"observation":original,"transition":prefix.len()}));
        prefix.push(step);
        state = next;
    }
    run["lifecycle"] = json!({"initial_state":initial_selector,"prefix":prefix,"bindings":native_bindings,
        "horizon":{"observations":run["observations"].as_array().unwrap().len(),"checkpoint":prefix.len()}});
    let bindings: RecordingWorkflowBindings = serde_json::from_value(json!({
        "authority":"recording-test", "entries":[
            {"observation":0,"instance":workflow_key(),"activation":activation_index},
            {"observation":1,"instance":workflow_key(),"activation":activation_index}
        ]
    }))
    .unwrap();
    let assess = |run: &Value, bindings: &RecordingWorkflowBindings| {
        let root = crate::route::TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        recording_assessment_native_prefixes(
            &system,
            run.to_string().as_bytes(),
            &fsl_semantics::model::observation::DocumentRef {
                authority: "test".to_owned(),
                identity: "incremental-recording".to_owned(),
            },
            fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
                compensation_limits: &Default::default(),
                execution_instance: None,
                workflow_bindings: Some(bindings),
            },
            &budget,
            &mut exec,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::PreparationOutput(0),
                form: "incremental-workflow-selection",
            },
        )
        .expect("the genuine recording owner settles")
    };
    let (settled, prefixes) = assess(&run, &bindings);
    let prefixes = prefixes.expect("the future original-index entry does not refuse a prefix");
    assert_eq!(prefixes.len(), 2);
    let first = prefixes[0]
        .native_facts()
        .expect("the actual first causal prefix");
    assert!(first.owner_refusal().is_none());
    assert!(first.evidence_refusal().is_none());
    assert!(prefixes[0]
        .obligations()
        .iter()
        .any(|row| row.witness == [1]));
    assert!(prefixes[0]
        .obligations()
        .iter()
        .flat_map(|row| &row.witness)
        .all(|index| *index == 1));
    assert!(Arc::ptr_eq(prefixes.last().unwrap(), &settled));
    let final_facts = settled.native_facts().unwrap();
    assert!(final_facts.owner_refusal().is_none());
    assert!(final_facts.evidence_refusal().is_none());
    // The receive appears only at the second causal prefix, at original index 0.
    let mut contradictory = serde_json::to_value(&bindings).unwrap();
    contradictory["entries"][0]["instance"] = json!(second_workflow_key());
    let contradictory = serde_json::from_value(contradictory).unwrap();
    let (contradicted, _) = assess(&run, &contradictory);
    let refusal = contradicted
        .native_facts()
        .unwrap()
        .evidence_refusal()
        .expect("the contradictory receive selection is refused");
    assert!(refusal.is_selection());
    assert_eq!(
        refusal.pointer(),
        Some("/workflow_bindings/entries/0/instance")
    );
    Ok(())
}

#[test]
#[trace("FSpec-FR-520-AC-23")]
fn empty_on_each_selection_binds_no_instance_and_supplies_no_lifecycle_authority() {
    use fsl_analyze::protocol_analysis::recording_workflow_bindings::RecordingWorkflowBindings;

    let package = crate::litmus::package_called(
        "analysis-unit",
        &order_protocol(true).replace("on origin", "on each (trigger: M::Cell)"),
    );
    let run = json!({
        "format":"filament.protocol-recording/1", "protocol":"Flow",
        "observations":[], "local_order":{}, "correlations":[],
        "closure":{"state":"closed","premises":[]}
    });
    let empty: RecordingWorkflowBindings = serde_json::from_value(json!({
        "authority":"recording-test", "entries":[]
    }))
    .unwrap();
    for bindings in [None, Some(&empty)] {
        let assessment = assess_recording(
            &package,
            run.to_string().as_bytes(),
            None,
            bindings,
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap();
        assert_eq!(assessment.global().label, "inconclusive");
        assert_eq!(
            assessment.global().cause.as_deref(),
            Some("incomplete-input")
        );
        assert!(!assessment.global().complete);
        assert!(assessment
            .obligations()
            .iter()
            .all(|row| row.obligation.instance.is_none()));
    }
}

fn protocol() -> fsl_package::CheckedPackage {
    crate::litmus::package_called("analysis-unit", &order_protocol(true))
}

pub(crate) fn recording(observations: Value, local_order: Value, closure_state: &str) -> Value {
    let premises = if closure_state == "closed" {
        json!([
            {"kind":"execution", "node":"Flow::Done"},
            {"kind":"branch", "node":"Flow::Main::Decide::no"},
            {"kind":"branch", "node":"Flow::Main::Decide::yes"}
        ])
    } else {
        json!([])
    };
    json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Flow",
        "observations": observations,
        "local_order": local_order,
        "correlations": [{"send": 0, "receive": 1}],
        "closure": {"state": closure_state, "premises": premises}
    })
}

pub(crate) fn paid_protocol() -> fsl_package::CheckedPackage {
    crate::fill::package(&crate::protocol_compensation::pay("true"))
}

fn paid_protocol_window() -> fsl_package::CheckedPackage {
    let protocol =
        crate::protocol_compensation::pay("true").replace("within [0, 10]", "within [0, 120]");
    crate::fill::package(&protocol)
}

fn delivery_protocol(policy: &str) -> fsl_package::CheckedPackage {
    let protocol = crate::analyze_cli_support::order_protocol(true).replace(
        "delivery exactly-once-premise",
        &format!("delivery {policy}"),
    );
    crate::litmus::package_called("analysis-unit", &protocol)
}

fn told_protocol() -> fsl_package::CheckedPackage {
    let source = crate::analyze_cli_support::order_protocol(true)
        .replace(
            "run sequence Main {",
            "channel Tell from Seller to Buyer carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\nrun sequence Main {",
        )
        .replace(
            "sequence Ship { }",
            "sequence Ship { send Told via Tell as (told: Ack) { true }; }",
        );
    crate::litmus::package_called("analysis-unit", &source)
}

pub(crate) fn paid_recording(observations: Value) -> Value {
    let local_order: Vec<usize> =
        (0..observations.as_array().expect("observations").len()).collect();
    json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Pay",
        "observations": observations,
        "local_order": {"w": local_order},
        "correlations": [],
        "closure": {"state": "open", "premises": []}
    })
}

/// Run one real `Pay` recording through global conformance, with its model
/// snapshots and recorded clock available to the analyzer.
fn global_pay_item(name: &str, body: &str, mut recording: Value) -> Value {
    use crate::analyze_cli_support::{analyze, request_over, Workspace};

    let identity = json!({"authority":"test", "identity":"recording"});
    recording["identity"] = identity.clone();
    recording = crate::recording_fixture::complete_origin_document(
        recording,
        serde_json::to_value(workflow_key()).expect("typed workflow key"),
        &[],
    );
    let ws = Workspace::new(name);
    ws.write("recording.json", recording.to_string().as_bytes());
    let mut documents = crate::fill::documents();
    documents.start("start", &[("c", 0)]);
    let snapshots: Vec<_> = documents.snapshots.into_values().collect();
    let path = request_over(
        &ws,
        &crate::fill::unit_text_with(crate::fill::PROTOCOL_PROFILE, body),
        &crate::fill::document(),
        &snapshots,
        json!({"items":[crate::recording_fixture::complete_item(
                       json!({"claim":"Pay", "kind":"global-conformance",
                       "recording":{"authority":"test","identity":"recording"}}),
                       crate::recording_fixture::fill_root(body, "Pay", "c"),
                       serde_json::to_value(workflow_key()).expect("typed workflow key"),
                       Some(crate::recording_fixture::fill_subject(body, "Pay", "cells", "c")))],
              "clocks":{"c":{"kind":"timed", "unit":"s"}}}),
    );
    crate::recording_fixture::append_documents(&path, vec![json!({"file": "recording.json"})]);
    analyze(&path).item(0)
}

fn duplicate_delivery_recording() -> Value {
    json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Flow",
        "observations": [
            {"kind": "send", "node": "Flow::Main::Placed", "role": "Buyer",
             "instance": workflow_key(), "keys": {"message": "m-1", "delivery": "d-0"},
             "record": {"ok": true}},
            {"kind": "receive", "node": "Flow::Main::Got", "role": "Seller",
             "instance": workflow_key(), "keys": {"message": "m-1", "delivery": "d-0"},
             "record": {"ok": true}},
            {"kind": "receive", "node": "Flow::Main::Got", "role": "Seller",
             "instance": workflow_key(), "keys": {"message": "m-1", "delivery": "d-1"},
             "record": {"ok": true}}
        ],
        "local_order": {"Buyer": [0], "Seller": [1, 2]},
        "correlations": [{"send": 0, "receive": 1}, {"send": 0, "receive": 2}],
        "closure": {"state": "open", "premises": []}
    })
}

fn assess_duplicate_delivery(
    policy: &str,
) -> fsl_analyze::protocol_analysis::recording::RecordingAssessment {
    let package = delivery_protocol(policy);
    let run = duplicate_delivery_recording();
    assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable delivery recording")
}

pub(crate) fn compensation_attempt(identity: &str, outcome: &str, retry_of: Option<&str>) -> Value {
    let mut keys = json!({
        "compensation_attempt": identity,
        "registration": "registration-1"
    });
    if let Some(predecessor) = retry_of {
        keys["retry_of"] = json!(predecessor);
    }
    json!({
        "kind": "compensation-attempt",
        "node": "Pay::Main::Paid",
        "role": "w",
        "instance": workflow_key(),
        "keys": keys,
        "outcome": outcome
    })
}

pub(crate) fn paid_effect(identity: &str, attempt: &str) -> Value {
    paid_effect_at(identity, attempt, 0)
}

fn paid_effect_at(identity: &str, attempt: &str, ordinal: u64) -> Value {
    json!({
        "kind": "effect",
        "node": "Pay::Main::Paid",
        "role": "w",
        "instance": workflow_key(),
        "keys": {
            "business_effect": identity,
            "attempt": attempt,
            "registration": "registration-1"
        },
        "occurrence": {"path": [], "ordinal": ordinal}
    })
}

/// Project recovery records from the same checked owner's original native checkpoints.
fn with_paid_recoveries(
    source: &str,
    checkpoints: &[FinalCheckpoint],
    inspect: impl Fn(&fsl_package::CheckedPackage, &[Value]),
) {
    use crate::recording_fixture::origin::{
        authored_checkpoint, with_fixture_routes_and_subject_for, FixtureModel,
    };

    with_fixture_routes_and_subject_for(
        source,
        "Pay",
        FixtureModel::Fill,
        Some(("c", "s")),
        |_, _, system, budget, cancel, definitions, _, package| {
            let recoveries: Vec<_> = checkpoints
                .iter()
                .map(|checkpoint| {
                    let completed = authored_checkpoint(
                        system,
                        budget,
                        cancel,
                        definitions.get(&0).expect("Refund definition"),
                        *checkpoint,
                    );
                    let mut recovery = completed["observations"]
                        .as_array()
                        .expect("authored observations")
                        .iter()
                        .find(|row| row["kind"] == "recovery")
                        .expect("the original native completion")
                        .clone();
                    recovery["instance"] = json!(workflow_key());
                    recovery
                })
                .collect();
            inspect(package, &recoveries);
        },
    );
}

fn assess_paid(
    observations: Value,
) -> fsl_analyze::protocol_analysis::recording::RecordingAssessment {
    let package = paid_protocol();
    let run = paid_recording(observations);
    assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable paid recording")
}

pub(crate) fn complete_observations() -> Value {
    json!([
        {"kind": "send", "node": "Flow::Main::Placed", "role": "Buyer",
         "instance": workflow_key(), "keys": {"message": "m-1", "delivery": "d-1"},
         "record": {"ok": true}},
        {"kind": "receive", "node": "Flow::Main::Got", "role": "Seller",
         "instance": workflow_key(), "keys": {"message": "m-1", "delivery": "d-1"},
         "record": {"ok": true}},
        {"kind": "case", "node": "Flow::Main::Decide::yes", "role": "Seller",
         "instance": workflow_key(), "keys": {}},
        {"kind": "finish", "node": "Flow::Done", "role": "Seller",
         "instance": workflow_key(), "keys": {}, "record": {"zz": true}}
    ])
}

/// Trace: FR-895-AC-1, FR-895-AC-3.
#[trace("FR-895-AC-1", "FR-895-AC-3", "FSpec-FR-059-AC-14")]
#[test]
fn a_closed_recording_assesses_observed_and_unobserved_obligations() {
    let package = protocol();
    let closed = recording(
        complete_observations(),
        json!({"Buyer": [0], "Seller": [1, 2, 3]}),
        "closed",
    );
    let assessed = assess_recording(
        &package,
        closed.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert_eq!(
        assessed.global().label,
        "proved",
        "{:#?}",
        assessed.obligations()
    );
    assert!(assessed
        .obligations()
        .iter()
        .all(|entry| entry.verdict == RecordingVerdict::Satisfied));

    let mut cut = complete_observations();
    cut.as_array_mut().expect("array").truncate(2);
    let open = recording(cut, json!({"Buyer": [0], "Seller": [1]}), "open");
    let assessed = assess_recording(
        &package,
        open.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert_eq!(
        assessed.global().label,
        "inconclusive",
        "{:#?}",
        assessed.obligations()
    );
    assert!(assessed.obligations().iter().any(|entry| {
        entry.obligation.kind == "control" && entry.verdict == RecordingVerdict::Pending
    }));
    assert!(assessed.obligations().iter().any(|entry| {
        entry.obligation.kind == "closure" && entry.verdict == RecordingVerdict::Pending
    }));
}

/// Trace: control obligations.
#[trace("FR-895-AC-1")]
#[test]
fn a_false_control_guard_on_a_second_instance_refutes() {
    let package = crate::litmus::package_called(
        "analysis-unit",
        &order_protocol(true).replace("on origin", "on each (trigger: M::Cell)"),
    );
    let run = json!({
        "format": "filament.protocol-recording/1",
        "protocol": "Flow",
        "observations": [
            {"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer", "instance": workflow_key(), "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":true}},
            {"kind":"receive", "node":"Flow::Main::Got", "role":"Seller", "instance": workflow_key(), "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":true}},
            {"kind":"case", "node":"Flow::Main::Decide::yes", "role":"Seller", "instance": workflow_key(), "keys":{}},
            {"kind":"finish", "node":"Flow::Done", "role":"Seller", "instance": workflow_key(), "keys":{}, "record":{"zz":true}},
            {"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer", "instance": second_workflow_key(), "keys":{"message":"m-2", "delivery":"d-2"}, "record":{"ok":false}},
            {"kind":"receive", "node":"Flow::Main::Got", "role":"Seller", "instance": second_workflow_key(), "keys":{"message":"m-2", "delivery":"d-2"}, "record":{"ok":false}},
            {"kind":"case", "node":"Flow::Main::Decide::yes", "role":"Seller", "instance": second_workflow_key(), "keys":{}},
            {"kind":"finish", "node":"Flow::Done", "role":"Seller", "instance": second_workflow_key(), "keys":{}, "record":{"zz":true}}
        ],
        "local_order":{"Buyer":[0,4], "Seller":[1,2,3,5,6,7]},
        "correlations":[{"send":0,"receive":1}, {"send":4,"receive":5}],
        "closure":{"state":"closed", "premises":[
            {"kind":"execution", "node":"Flow::Done", "instance":workflow_key()},
            {"kind":"branch", "node":"Flow::Main::Decide::no", "instance":workflow_key()},
            {"kind":"branch", "node":"Flow::Main::Decide::yes", "instance":workflow_key()},
            {"kind":"execution", "node":"Flow::Done", "instance":second_workflow_key()},
            {"kind":"branch", "node":"Flow::Main::Decide::no", "instance":second_workflow_key()},
            {"kind":"branch", "node":"Flow::Main::Decide::yes", "instance":second_workflow_key()}
        ]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        None,
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert_eq!(
        assessed.global().label,
        "refuted",
        "{:#?}",
        assessed.obligations()
    );
    assert!(assessed.obligations().iter().any(|entry| {
        entry.obligation.kind == "control"
            && entry.obligation.instance.as_ref() == Some(&second_workflow_key())
            && entry.obligation.node.as_deref() == Some("Flow::Main::Decide")
            && entry.verdict == RecordingVerdict::Violated
    }));
}

/// Trace: closed-history scope.
#[trace("FR-895-AC-3")]
#[test]
fn an_empty_closed_recording_does_not_prove_vacuously() {
    let package = protocol();
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Flow",
        "observations":[], "local_order":{}, "correlations":[],
        "closure":{"state":"closed", "premises":[
            {"kind":"execution", "node":"Flow::Done"},
            {"kind":"branch", "node":"Flow::Main::Decide::no"},
            {"kind":"branch", "node":"Flow::Main::Decide::yes"}
        ]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert_ne!(
        assessed.global().label,
        "proved",
        "{:#?}",
        assessed.obligations()
    );
    assert!(assessed.obligations().iter().any(|entry| {
        entry.obligation.kind == "closure" && entry.verdict == RecordingVerdict::Violated
    }));
}

/// FR-990: `incomplete` is a valid closure state, but it cannot settle a
/// missing closure obligation or produce complete global success.
#[trace("TC-2801", "FR-990-AC-3")]
#[test]
fn an_incomplete_closure_is_admitted_and_keeps_closure_pending() {
    let package = protocol();
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Flow",
        "observations":[], "local_order":{}, "correlations":[],
        "closure":{"state":"incomplete", "premises":[]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("incomplete is an admitted closure state");
    assert_eq!(assessed.closure().state, "incomplete");
    assert_eq!(
        assessed.global().label,
        "inconclusive",
        "{:#?}",
        assessed.obligations()
    );
    assert!(!assessed.global().complete);
    assert!(assessed.obligations().iter().any(|entry| {
        entry.obligation.kind == "closure" && entry.verdict == RecordingVerdict::Pending
    }));
}

/// FR-990 closure identity includes each activated member of a fan-out
/// branch, grounded by that member's FR-737 object reference.
#[trace("TC-2831", "FR-990-AC-6")]
#[test]
fn fanout_branch_closure_premises_include_each_role_instance() {
    let run_body = "sequence Main { parallel Both { branch left sequence Left { event LeftWork by r as (left_worked: Boolean) { true }; } branch right sequence Right { event RightWork by r as (right_worked: Boolean) { true }; } } join all [left, right]; }";
    let source = crate::protocol_roles::unit(
        crate::protocol_roles::ORIGIN,
        &crate::protocol_roles::role(2, "workflow"),
        "",
        run_body,
    );
    let package = crate::fill::package(&source);
    let member = |identity: &str| json!({"authority":"test", "identity":identity});
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"R",
        "observations":[
            {"kind":"event", "node":"R::Main::Both::left::Left::LeftWork", "role":"r", "role_instance":member("cell-a"), "keys":{}, "record":true},
            {"kind":"event", "node":"R::Main::Both::left::Left::LeftWork", "role":"r", "role_instance":member("cell-b"), "keys":{}, "record":true},
            {"kind":"event", "node":"R::Main::Both::right::Right::RightWork", "role":"r", "role_instance":member("cell-a"), "keys":{}, "record":true},
            {"kind":"event", "node":"R::Main::Both::right::Right::RightWork", "role":"r", "role_instance":member("cell-b"), "keys":{}, "record":true}
        ],
        "local_order":{"r":[0,1,2,3]}, "correlations":[],
        "closure":{"state":"closed", "premises":[
            {"kind":"execution", "node":"R::Done"},
            {"kind":"branch", "node":"R::Main::Both::left", "role_instance":member("cell-a")},
            {"kind":"branch", "node":"R::Main::Both::left", "role_instance":member("cell-b")},
            {"kind":"branch", "node":"R::Main::Both::right", "role_instance":member("cell-a")},
            {"kind":"branch", "node":"R::Main::Both::right", "role_instance":member("cell-b")}
        ]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("complete per-member fan-out premise set");
    let role_instance =
        |identity: &str| fsl_analyze::protocol_analysis::recording::RecordingRoleInstance {
            authority: "test".to_owned(),
            identity: identity.to_owned(),
        };
    let branch =
        |node: &str, identity: &str| fsl_analyze::protocol_analysis::recording::RecordingPremise {
            kind: fsl_analyze::protocol_analysis::recording::RecordingPremiseKind::Branch,
            instance: None,
            node: node.to_owned(),
            role_instance: Some(role_instance(identity)),
        };
    assert_eq!(
        assessed.closure().premises,
        vec![
            fsl_analyze::protocol_analysis::recording::RecordingPremise {
                kind: fsl_analyze::protocol_analysis::recording::RecordingPremiseKind::Execution,
                instance: None,
                node: "R::Done".to_owned(),
                role_instance: None,
            },
            branch("R::Main::Both::left", "cell-a"),
            branch("R::Main::Both::left", "cell-b"),
            branch("R::Main::Both::right", "cell-a"),
            branch("R::Main::Both::right", "cell-b"),
        ]
    );
    assert_eq!(
        assessed.global().label,
        "inconclusive",
        "{:#?}",
        assessed.obligations()
    );
    assert!(!assessed.global().complete);
    assert!(assessed.obligations().iter().any(|entry| {
        entry.obligation.kind == "closure" && entry.verdict == RecordingVerdict::Pending
    }));
    assert!(assessed.obligations().iter().any(|entry| {
        entry.obligation.kind == "join"
            && entry.obligation.node.as_deref() == Some("R::Main::Both")
            && entry.verdict == RecordingVerdict::Satisfied
    }));

    let mut omitted = run.clone();
    omitted["closure"]["premises"]
        .as_array_mut()
        .expect("closure premises")
        .remove(2);
    let refusal = assess_recording(
        &package,
        omitted.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("an omitted observed fan-out member is refused");
    assert!(
        format!("{refusal}").contains("closure premise set"),
        "{refusal:?}"
    );

    let mut crossed = run;
    crossed["closure"]["premises"][1]["role_instance"] = member("cell-z");
    let refusal = assess_recording(
        &package,
        crossed.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("a cross-wired fan-out member is refused");
    assert!(
        format!("{refusal}").contains("closure premise set"),
        "{refusal:?}"
    );
}

/// Fan-out branch closure is member-scoped for every checked join policy.
#[trace("TC-2831", "FR-990-AC-6")]
#[test]
fn fanout_join_policies_do_not_reuse_a_member_closure_for_another_member() {
    let policies = [
        ("join all [left, right];", false),
        ("join any [left, right] outstanding continue;", false),
        ("join quorum(1) [left, right] outstanding continue;", false),
        (
            "join predicate(both) [left, right] outstanding continue;",
            true,
        ),
    ];
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"R",
        "observations":[
            {"kind":"event", "node":"R::Main::Both::left::Left::LeftWork", "role":"r", "role_instance":{"authority":"test","identity":"cell-a"}, "keys":{}, "record":true},
            {"kind":"event", "node":"R::Main::Both::left::Left::LeftWork", "role":"r", "role_instance":{"authority":"test","identity":"cell-b"}, "keys":{}, "record":true},
            {"kind":"event", "node":"R::Main::Both::right::Right::RightWork", "role":"r", "role_instance":{"authority":"test","identity":"cell-a"}, "keys":{}, "record":true},
            {"kind":"event", "node":"R::Main::Both::right::Right::RightWork", "role":"r", "role_instance":{"authority":"test","identity":"cell-b"}, "keys":{}, "record":true}
        ],
        "local_order":{"r":[0,1,2,3]}, "correlations":[],
        "closure":{"state":"open", "premises":[
            {"kind":"branch", "node":"R::Main::Both::left", "role_instance":{"authority":"test","identity":"cell-a"}},
            {"kind":"branch", "node":"R::Main::Both::right", "role_instance":{"authority":"test","identity":"cell-a"}}
        ]}
    });
    for (policy, needs_predicate) in policies {
        let run_body = format!(
            "sequence Main {{ parallel Both {{ branch left sequence Left {{ event LeftWork by r as (left_worked: Boolean) {{ true }}; }} branch right sequence Right {{ event RightWork by r as (right_worked: Boolean) {{ true }}; }} }} {policy} }}"
        );
        let mut source = crate::protocol_roles::unit(
            crate::protocol_roles::ORIGIN,
            &crate::protocol_roles::role(2, "workflow"),
            "",
            &run_body,
        );
        if needs_predicate {
            source = format!(
                "function both using v(left: Boolean, right: Boolean): Boolean pure {{ left and right }}\n{source}"
            );
        }
        let package = crate::fill::package(&source);
        let assessed = assess_recording(
            &package,
            run.to_string().as_bytes(),
            Some(&workflow_key()),
            None,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("readable partial fan-out closure");
        assert!(
            assessed.obligations().iter().any(|entry| {
                entry.obligation.kind == "join"
                    && entry.obligation.node.as_deref() == Some("R::Main::Both")
                    && entry.verdict == RecordingVerdict::Pending
            }),
            "policy {policy}: {:#?}",
            assessed.obligations()
        );
    }
}

/// Trace: FR-895-AC-4.
#[trace("FR-895-AC-4")]
#[test]
fn an_undeclared_role_is_a_correspondence_refusal() {
    let package = protocol();
    let run = recording(
        json!([{
            "kind": "send", "node": "Flow::Main::Placed", "role": "Courier",
            "instance": workflow_key(), "keys": {"message": "m-1", "delivery": "d-1"}
        }]),
        json!({"Courier": [0]}),
        "open",
    );
    let refusal = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("role is absent");
    assert_eq!(refusal.code().cause(), "missing-name");
    assert_eq!(refusal.position(), Some(0));
}

/// Trace: FR-895-AC-5.
#[trace("FR-895-AC-5")]
#[test]
fn a_declared_but_wrongly_owned_role_is_an_unexpected_observation() {
    let package = protocol();
    let run = json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Flow",
        "observations": [{
            "kind": "send", "node": "Flow::Main::Placed", "role": "Seller",
            "instance": workflow_key(), "keys": {"message": "m-1", "delivery": "d-1"},
            "record": {"ok": true}
        }],
        "local_order": {"Seller": [0]},
        "correlations": [],
        "closure": {"state": "open", "premises": []}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("known role and node");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "enabledness"
                && entry.verdict == RecordingVerdict::Violated
                && entry.cause
                    == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Unexpected)
                && entry.witness == [0]
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// Trace: enabledness.
#[trace("FR-895-AC-1")]
#[test]
fn a_node_repeated_outside_a_repeat_is_unexpected() {
    let package = protocol();
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Flow",
        "observations":[
            {"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer", "instance": workflow_key(), "keys":{"message":"m-1", "delivery":"d-1"}},
            {"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer", "instance": workflow_key(), "keys":{"message":"m-2", "delivery":"d-2"}}
        ],
        "local_order":{"Buyer":[0,1]}, "correlations":[],
        "closure":{"state":"open", "premises":[]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert!(assessed.obligations().iter().any(|entry| {
        entry.obligation.kind == "enabledness"
            && entry.obligation.node.as_deref() == Some("Flow::Main::Placed")
            && entry.verdict == RecordingVerdict::Violated
            && entry.cause
                == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Unexpected)
    }));
}

/// Trace: choice exclusivity.
#[trace("FR-895-AC-1")]
#[test]
fn two_cases_of_one_choice_are_not_a_single_decision() {
    let package = protocol();
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Flow",
        "observations":[
            {"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer", "instance": workflow_key(), "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":true}},
            {"kind":"receive", "node":"Flow::Main::Got", "role":"Seller", "instance": workflow_key(), "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":true}},
            {"kind":"case", "node":"Flow::Main::Decide::yes", "role":"Seller", "instance": workflow_key(), "keys":{}},
            {"kind":"case", "node":"Flow::Main::Decide::no", "role":"Seller", "instance": workflow_key(), "keys":{}}
        ],
        "local_order":{"Buyer":[0], "Seller":[1,2,3]},
        "correlations":[{"send":0,"receive":1}],
        "closure":{"state":"open", "premises":[]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert_eq!(
        assessed.global().label,
        "refuted",
        "{:#?}",
        assessed.obligations()
    );
    assert!(assessed.obligations().iter().any(|entry| {
        entry.obligation.kind == "enabledness"
            && entry.obligation.node.as_deref() == Some("Flow::Main::Decide::no")
            && entry.verdict == RecordingVerdict::Violated
    }));
}

/// Trace: FR-895-AC-5.
#[trace("FR-895-AC-5")]
#[test]
fn a_send_in_an_unselected_choice_branch_is_unexpected() {
    let package = told_protocol();
    let run = json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Flow",
        "observations": [{
            "kind": "send", "node": "Flow::Main::Decide::yes::Ship::Told", "role": "Seller",
            "instance": workflow_key(), "keys": {"message": "m-1", "delivery": "d-1"},
            "record": {"ok": true}
        }],
        "local_order": {"Seller": [0]},
        "correlations": [],
        "closure": {"state": "open", "premises": []}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("known send node");
    assert_eq!(assessed.global().label, "refuted");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "enabledness"
                && entry.verdict == RecordingVerdict::Violated
                && entry.cause
                    == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Unexpected)
                && entry.witness == [0]
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// Trace: closed-path reachability.
#[trace("FR-895-AC-1")]
#[test]
fn a_closed_path_does_not_require_actions_in_an_unselected_case() {
    let package = told_protocol();
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Flow",
        "observations":[
            {"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer", "instance": workflow_key(), "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":false}},
            {"kind":"receive", "node":"Flow::Main::Got", "role":"Seller", "instance": workflow_key(), "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":false}},
            {"kind":"case", "node":"Flow::Main::Decide::no", "role":"Seller", "instance": workflow_key(), "keys":{}},
            {"kind":"finish", "node":"Flow::Done", "role":"Seller", "instance": workflow_key(), "keys":{}, "record":{"zz":true}}
        ],
        "local_order":{"Buyer":[0], "Seller":[1,2,3]},
        "correlations":[{"send":0,"receive":1}],
        "closure":{"state":"closed", "premises":[
            {"kind":"execution", "node":"Flow::Done"},
            {"kind":"branch", "node":"Flow::Main::Decide::no"},
            {"kind":"branch", "node":"Flow::Main::Decide::yes"}
        ]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert_ne!(
        assessed.global().label,
        "refuted",
        "{:#?}",
        assessed.obligations()
    );
    assert!(!assessed.obligations().iter().any(|entry| {
        entry.obligation.kind == "causal-edge"
            && entry
                .obligation
                .node
                .as_deref()
                .is_some_and(|node| node.contains("Told"))
            && entry.verdict == RecordingVerdict::Violated
    }));
}

/// Trace: TC-2530.
#[trace("TC-2530")]
#[test]
fn a_false_bound_event_constraint_is_a_violated_obligation() {
    let source = crate::analyze_cli_support::order_protocol(true).replace(
        "send Placed via Order as (placed: Ack) { true };",
        "send Placed via Order as (placed: Ack) { placed.ok };",
    );
    let package = crate::litmus::package_called("analysis-unit", &source);
    let run = json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Flow",
        "observations": [{
            "kind": "send", "node": "Flow::Main::Placed", "role": "Buyer",
            "instance": workflow_key(), "keys": {"message": "m-1", "delivery": "d-1"},
            "record": {"ok": false}
        }],
        "local_order": {"Buyer": [0]},
        "correlations": [],
        "closure": {"state": "open", "premises": []}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("known event node");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "constraint"
                && entry.obligation.node.as_deref() == Some("Flow::Main::Placed")
                && entry.verdict == RecordingVerdict::Violated
                && entry.cause
                    == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Unexpected)
                && entry.witness == [0]
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// Trace: FR-895-AC-2.
#[trace("FR-895-AC-2")]
#[test]
fn receive_before_send_is_a_causal_order_violation() {
    let source = crate::analyze_cli_support::order_protocol(true)
        .replace(
            "channel Order from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;",
            "channel Order from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\nchannel Return from Seller to Buyer carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;",
        )
        .replace(
            "receive Got via Order of Placed as (got: Ack) { true };",
            "receive Got via Order of Placed as (got: Ack) { true };\nsend Confirm via Return as (confirm: Ack) { true };\nreceive Confirmed via Return of Confirm as (confirmed: Ack) { true };",
        );
    let package = crate::litmus::package_called("analysis-unit", &source);
    let run = json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Flow",
        "observations": [
            {"kind": "receive", "node": "Flow::Main::Got", "role": "Seller",
             "instance": workflow_key(), "keys": {"message": "m-1", "delivery": "d-1"},
             "record": {"ok": true}},
            {"kind": "send", "node": "Flow::Main::Confirm", "role": "Seller",
             "instance": workflow_key(), "keys": {"message": "m-2", "delivery": "d-2"},
             "record": {"ok": true}},
            {"kind": "receive", "node": "Flow::Main::Confirmed", "role": "Buyer",
             "instance": workflow_key(), "keys": {"message": "m-2", "delivery": "d-2"},
             "record": {"ok": true}},
            {"kind": "send", "node": "Flow::Main::Placed", "role": "Buyer",
             "instance": workflow_key(), "keys": {"message": "m-1", "delivery": "d-1"},
             "record": {"ok": true}}
        ],
        "local_order": {"Seller": [0, 1], "Buyer": [2, 3]},
        "correlations": [{"send": 1, "receive": 2}, {"send": 3, "receive": 0}],
        "closure": {"state": "closed", "premises": [
            {"kind":"execution", "node":"Flow::Done"},
            {"kind":"branch", "node":"Flow::Main::Decide::no"},
            {"kind":"branch", "node":"Flow::Main::Decide::yes"}
        ]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("well-formed recording");
    assert_eq!(assessed.global().label, "refuted");
    assert_eq!(
        assessed.trace_position(),
        Some(0),
        "{:#?}",
        assessed.obligations()
    );
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "causal-order"
                && entry.verdict == RecordingVerdict::Violated
                && entry.cause
                    == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Misordered)
                && entry.witness == [0, 3]
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// Trace: FR-895-AC-6.
#[trace("FR-895-AC-6", "FR-895-AC-52", "FR-990-AC-16", "FSpec-FR-059-AC-9")]
#[test]
fn compensation_windows_use_declared_clock_and_remain_pending_without_a_reading() {
    let package = paid_protocol_window();
    let assess = |clocks: Value, closure: &str| {
        let mut attempt = compensation_attempt("comp-1", "successful", None);
        attempt["clocks"] = clocks;
        let observations = json!([attempt]);
        let mut run = paid_recording(observations.clone());
        run["closure"]["state"] = json!(closure);
        if closure == "closed" {
            run["closure"]["premises"] = json!([
                {"kind":"execution", "node":"Pay::Done"}
            ]);
        }
        assess_recording(
            &package,
            run.to_string().as_bytes(),
            Some(&workflow_key()),
            None,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("readable recording")
    };

    let out_of_window = assess(json!({"c": 130}), "open");
    assert!(
        out_of_window.obligations().iter().any(|entry| {
            entry.obligation.kind == "window"
                && entry.verdict == RecordingVerdict::Violated
                && entry.witness == [0]
        }),
        "{:#?}",
        out_of_window.obligations()
    );

    let missing_reading = assess(json!({}), "open");
    assert!(
        missing_reading.obligations().iter().any(|entry| {
            entry.obligation.kind == "window"
                && entry.verdict == RecordingVerdict::Pending
                && entry.witness.is_empty()
        }),
        "{:#?}",
        missing_reading.obligations()
    );
    let serialized = serde_json::to_value(&missing_reading).expect("assessment serializes");
    let window = serialized["obligations"]
        .as_array()
        .expect("obligations")
        .iter()
        .find(|row| row["obligation"]["kind"] == "window")
        .expect("window row");
    assert_eq!(window["witness"], json!([]));

    let closed_missing = assess(json!({}), "closed");
    let window = closed_missing
        .obligations()
        .iter()
        .find(|entry| entry.obligation.kind == "window")
        .expect("window row");
    assert_eq!(window.verdict, RecordingVerdict::Violated);
    assert_eq!(
        window.cause,
        Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Missing)
    );
    assert!(window.witness.is_empty());

    let assert_batch_incremental_parity = |clocks: Value| {
        let mut observation = compensation_attempt("comp-1", "successful", None);
        observation["clocks"] = clocks;
        let recording = paid_recording(json!([observation]));
        let batch = assess_recording(
            &package,
            recording.to_string().as_bytes(),
            Some(&workflow_key()),
            None,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("batch assessment");
        let mut incremental = None;
        for observations in recording["observations"].as_array().expect("observations") {
            let prefix = paid_recording(json!([observations]));
            incremental = Some(
                assess_recording(
                    &package,
                    prefix.to_string().as_bytes(),
                    Some(&workflow_key()),
                    None,
                    &mut crate::route::TestRoot::new().exec(),
                )
                .expect("incremental assessment"),
            );
        }
        assert_assessment_parity(&incremental.expect("one recorded attempt"), &batch);
    };
    assert_batch_incremental_parity(json!({"c": 130}));
    assert_batch_incremental_parity(json!({}));
}

fn assert_duplicate_effects(assessment: &RecordingAssessment, expected: &[[usize; 2]]) {
    use fsl_analyze::protocol_analysis::recording::RecordingCause;

    let rows: Vec<_> = assessment
        .obligations()
        .iter()
        .filter(|row| row.obligation.kind == "duplicate-effect")
        .collect();
    assert_eq!(rows.len(), expected.len(), "{rows:?}");
    if !rows.is_empty() {
        assert_eq!(assessment.global().label, "refuted");
    }
    for pair in rows.windows(2) {
        assert_ne!(pair[0].publication_key, pair[1].publication_key);
    }
    let facts: Vec<_> = assessment
        .facts()
        .iter()
        .filter_map(|fact| match fact {
            RecordingFact::DuplicateBusinessEffect { observations, .. } => Some(observations),
            _ => None,
        })
        .collect();
    assert_eq!(facts.len(), expected.len());
    for ((row, indices), witness) in rows.iter().zip(facts).zip(expected) {
        assert_eq!(row.verdict, RecordingVerdict::Violated);
        assert_eq!(row.cause, Some(RecordingCause::Duplicated));
        assert_eq!(row.obligation.node.as_deref(), Some("Pay::Main::Paid"));
        assert_eq!(row.obligation.instance.as_ref(), Some(&workflow_key()));
        assert_eq!(row.witness.as_slice(), witness);
        assert_eq!(indices.as_slice(), witness);
    }
}

fn independent_pay() -> fsl_package::CheckedPackage {
    crate::fill::package(&crate::protocol_compensation::pay("true").replace(
        "role w on M::Cell;",
        "role w on M::Cell; role observer on M::Cell;",
    ))
}

pub(crate) fn independent_effect(key: &str) -> Value {
    let mut effect = paid_effect(key, "operation-1");
    effect["role"] = json!("observer");
    effect["keys"]["registration"] = json!("registration-2");
    effect
}

fn assert_m_z_a(package: &fsl_package::CheckedPackage, [m, z, a]: [usize; 3]) {
    let mut observations = vec![Value::Null; 3];
    observations[m] = independent_effect("m");
    observations[z] = paid_effect("z", "operation-1");
    observations[a] = paid_effect("a", "operation-1");
    let mut run = paid_recording(Value::Array(observations));
    run["local_order"] = json!({"w":[z,a],"observer":[m]});
    let assessment = assess_recording(
        package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("independent observer");
    assert_duplicate_effects(&assessment, &[[m, z], [m, a]]);
    let keys: Vec<_> = assessment
        .facts()
        .iter()
        .filter_map(|fact| match fact {
            RecordingFact::DuplicateBusinessEffect {
                business_effect_keys,
                ..
            } => Some(business_effect_keys),
            _ => None,
        })
        .collect();
    assert_eq!(json!(keys), json!([["m", "z"], ["m", "a"]]));
}

#[trace("FR-895-AC-71", "FSpec-FR-059-AC-16", "FR-894-AC-2")]
#[test]
fn duplicate_effect_z_before_a_with_independent_m_orders_m_z_a() {
    assert_m_z_a(&independent_pay(), [2, 0, 1]);
}

#[trace("FR-895-AC-71", "FSpec-FR-059-AC-16", "FR-894-AC-2")]
#[test]
fn duplicate_effect_is_independent_of_array_permutation() {
    let package = independent_pay();
    for permutation in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        assert_m_z_a(&package, permutation);
    }
}

#[trace("FR-895-AC-71", "FSpec-FR-059-AC-16", "FR-894-AC-2")]
#[test]
fn duplicate_effect_unordered_tie_chooses_least_identity() {
    let mut run = paid_recording(json!([
        paid_effect("z", "operation-1"),
        independent_effect("a")
    ]));
    run["local_order"] = json!({"w":[0],"observer":[1]});
    for (index, byte) in [10, 2].into_iter().enumerate() {
        run["observations"][index]["keys"]["business_effect"] = json!({
            "authority":"test","kind":"business-effect","identity":[byte]
        });
    }
    let assessment = assess_recording(
        &independent_pay(),
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("independent effects");
    assert_duplicate_effects(&assessment, &[[1, 0]]);
}

#[trace("FR-895-AC-71", "FSpec-FR-059-AC-16", "FR-894-AC-2")]
#[test]
fn duplicate_effect_third_distinct_effect_pairs_with_first() {
    let assessment = assess_paid(json!([
        paid_effect("z", "op"),
        paid_effect("a", "op"),
        paid_effect("m", "op")
    ]));
    assert_duplicate_effects(&assessment, &[[0, 1], [0, 2]]);
}

#[trace("FR-895-AC-71", "FSpec-FR-059-AC-16", "FR-894-AC-4")]
#[test]
fn duplicate_effect_equal_replay_adds_no_obligation() {
    let effect = paid_effect("z", "op");
    let assessment = assess_paid(json!([effect, effect]));
    assert_duplicate_effects(&assessment, &[]);
    assert!(assessment.facts().iter().any(|fact| matches!(
        fact,
        RecordingFact::ReplayedObservation {
            observations: 2,
            ..
        }
    )));
}

#[trace("FR-895-AC-71", "FSpec-FR-059-AC-16", "FR-894-AC-2")]
#[test]
fn duplicate_effect_two_keys_contradictory_reuse_is_duplicate() {
    let assessment = assess_paid(json!([paid_effect("z", "op"), paid_effect("a", "op")]));
    assert_duplicate_effects(&assessment, &[[0, 1]]);
}

#[trace("FR-895-AC-71", "FSpec-FR-059-AC-16")]
#[test]
fn duplicate_effect_malformed_identity_is_refused_before_counting() {
    let package = paid_protocol();
    for key in [
        Value::Null,
        json!({"kind":"delivery","authority":"A","identity":[1]}),
        json!({"kind":"business-effect","authority":"","identity":[1]}),
        json!({"kind":"business-effect","authority":"A","identity":[]}),
        json!({"kind":"business-effect","authority":"A","identity":[256]}),
    ] {
        let mut malformed = paid_effect("z", "op");
        malformed["keys"]["business_effect"] = key;
        for (observations, position) in [
            (json!([malformed]), 0),
            (json!([malformed, malformed]), 0),
            (json!([paid_effect("a", "op"), malformed]), 1),
        ] {
            let run = paid_recording(observations);
            let refusal = assess_recording(
                &package,
                run.to_string().as_bytes(),
                Some(&workflow_key()),
                None,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect_err("each business-effect identity must be valid");
            assert_eq!(refusal.cause(), "invalid-value");
            assert_eq!(
                refusal.pointer(),
                Some(format!("/observations/{position}/keys/business_effect").as_str())
            );
        }
    }
}

#[trace("FR-895-AC-71", "FSpec-FR-059-AC-16")]
#[test]
fn duplicate_effect_one_key_unequal_facts_is_identity_refusal() {
    let run = paid_recording(json!([paid_effect("z", "op-1"), paid_effect("z", "op-2")]));
    let refusal = assess_recording(
        &paid_protocol(),
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("identity contradiction before obligations");
    assert_eq!(refusal.cause(), "invalid-value");
    assert_eq!(refusal.pointer(), Some("/observations/1/keys/attempt"));
}

#[trace("FR-895-AC-71", "FSpec-FR-059-AC-16", "FR-895-AC-61")]
#[test]
fn duplicate_effect_witness_indices_survive_prefix_remap() {
    use fsl_analyze::protocol_analysis::recording::assess_recording_incrementally;
    let mut run = paid_recording(json!([
        paid_effect("m", "op"),
        paid_effect("a", "op"),
        paid_effect("z", "op")
    ]));
    run["local_order"] = json!({"w":[2,1,0]});
    let prefixes = assess_recording_incrementally(
        &paid_protocol(),
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("causal prefixes");
    assert_duplicate_effects(&prefixes[0], &[]);
    assert_duplicate_effects(&prefixes[1], &[[2, 1]]);
    assert_duplicate_effects(&prefixes[2], &[[2, 1], [2, 0]]);
}

/// Trace: FR-894-AC-2, TC-2528.
#[trace("TC-2528", "FR-894-AC-2")]
#[test]
fn two_effect_keys_for_one_paid_occurrence_report_a_duplicate_fact() {
    let assessed = assess_paid(json!([
        paid_effect("effect-1", "operation-1"),
        paid_effect("effect-2", "operation-1")
    ]));

    let duplicates: Vec<_> = assessed
        .facts()
        .iter()
        .filter_map(|fact| match fact {
            RecordingFact::DuplicateBusinessEffect {
                registration,
                occurrence,
                business_effect_keys,
                value,
                ..
            } => Some((registration, occurrence, business_effect_keys, value)),
            _ => None,
        })
        .collect();
    assert_eq!(duplicates.len(), 1, "{:#?}", assessed.facts());
    assert_eq!(duplicates[0].0, &Some(json!("registration-1")));
    assert_eq!(duplicates[0].1.instance, workflow_key());
    assert_eq!(duplicates[0].1.node, "Pay::Main::Paid");
    assert_eq!(duplicates[0].1.path, json!([]));
    assert_eq!(duplicates[0].1.ordinal, 0);
    assert_eq!(duplicates[0].2, &vec![json!("effect-1"), json!("effect-2")]);
    assert_eq!(duplicates[0].3, "duplicate");
    let facts = serde_json::to_value(assessed.facts()).expect("facts serialize");
    assert!(facts.as_array().is_some_and(|facts| {
        facts
            .iter()
            .any(|fact| fact["kind"] == "duplicate-business-effect")
    }));
}

/// Trace: FR-894-AC-3, TC-2528.
#[trace("TC-2528", "FR-894-AC-3")]
#[test]
fn failed_attempt_then_successful_retry_has_one_effect_and_no_duplicate() {
    let source = PAY.to_owned();
    with_paid_recoveries(
        &source,
        &[FinalCheckpoint::Recovered],
        |package, recoveries| {
            let recovery = recoveries[0].clone();
            let run = paid_recording(json!([
                {"kind":"attempt", "node":"Pay::Main::C", "role":"w",
                 "instance":workflow_key(), "keys":{"attempt":"operation-1"},
                 "outcome":"failed"},
                {"kind":"attempt", "node":"Pay::Main::C", "role":"w",
                 "instance":workflow_key(),
                 "keys":{"attempt":"operation-2", "retry_of":"operation-1"},
                 "outcome":"successful"},
                paid_effect("effect-2", "operation-2"),
                compensation_attempt("comp-1", "failed", None),
                compensation_attempt("comp-2", "successful", Some("comp-1")),
                recovery.clone()
            ]));
            let assessed = assess_recording(
                package,
                run.to_string().as_bytes(),
                Some(&workflow_key()),
                None,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("readable forward attempts with original recovery evidence");
            let attempts: Vec<_> = assessed
                .facts()
                .iter()
                .filter(|fact| matches!(fact, RecordingFact::AttemptOutcome { .. }))
                .collect();
            assert_eq!(
                serde_json::to_value(attempts).expect("attempt facts"),
                json!([
                    {"kind":"attempt-outcome", "attempt":"operation-1",
                     "outcome":"failed", "observation":0},
                    {"kind":"attempt-outcome", "attempt":"operation-2", "retry_of":"operation-1",
                     "outcome":"successful", "observation":1},
                    {"kind":"attempt-outcome", "attempt":"comp-1", "registration":"registration-1",
                     "outcome":"failed", "observation":3},
                    {"kind":"attempt-outcome", "attempt":"comp-2", "registration":"registration-1",
                     "retry_of":"comp-1", "outcome":"successful", "observation":4}
                ])
            );
            let successful_forward: Vec<_> = assessed
                .facts()
                .iter()
                .filter_map(|fact| match fact {
                    RecordingFact::AttemptOutcome {
                        attempt,
                        registration: None,
                        outcome,
                        ..
                    } if outcome == "successful" => Some(attempt),
                    _ => None,
                })
                .collect();
            let effects: Vec<_> = run["observations"]
                .as_array()
                .expect("observations")
                .iter()
                .filter(|row| row["kind"] == "effect")
                .collect();
            assert_eq!(effects.len(), 1, "the failed forward attempt has no effect");
            assert_eq!(successful_forward.len(), 1);
            assert_eq!(&effects[0]["keys"]["attempt"], successful_forward[0]);
            assert_eq!(effects[0]["keys"]["business_effect"], "effect-2");
            assert_eq!(effects[0]["keys"]["registration"], "registration-1");
            assert_eq!(effects[0]["occurrence"], json!({"path":[], "ordinal":0}));
            assert!(!assessed
                .facts()
                .iter()
                .any(|fact| matches!(fact, RecordingFact::DuplicateBusinessEffect { .. })));
            let recoveries: Vec<_> = assessed
                .facts()
                .iter()
                .filter(|fact| matches!(fact, RecordingFact::Recovery { .. }))
                .collect();
            assert_eq!(
                serde_json::to_value(recoveries).expect("recovery facts"),
                json!([
                    {"kind":"recovery", "registration":"registration-1",
                     "outcome":"successful", "observation":5}
                ])
            );
        },
    );
}

/// Trace: FR-894-AC-3, TC-2528.
#[trace("TC-2528", "FR-894-AC-3")]
#[test]
fn two_successful_attempt_effects_keep_outcomes_beside_the_duplicate_fact() {
    let source = PAY.to_owned();
    with_paid_recoveries(
        &source,
        &[FinalCheckpoint::Recovered],
        |package, recoveries| {
            let recovery = recoveries[0].clone();
            let run = paid_recording(json!([
                {"kind":"attempt", "node":"Pay::Main::C", "role":"w",
                 "instance":workflow_key(), "keys":{"attempt":"operation-1"},
                 "outcome":"successful"},
                paid_effect("effect-1", "operation-1"),
                {"kind":"attempt", "node":"Pay::Main::C", "role":"w",
                 "instance":workflow_key(),
                 "keys":{"attempt":"operation-2", "retry_of":"operation-1"},
                 "outcome":"successful"},
                paid_effect("effect-2", "operation-2"),
                compensation_attempt("comp-1", "successful", None),
                compensation_attempt("comp-2", "successful", Some("comp-1")),
                recovery.clone()
            ]));
            let assessed = assess_recording(
                package,
                run.to_string().as_bytes(),
                Some(&workflow_key()),
                None,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("readable forward attempts with original recovery evidence");
            let attempts: Vec<_> = assessed
                .facts()
                .iter()
                .filter(|fact| matches!(fact, RecordingFact::AttemptOutcome { .. }))
                .collect();
            assert_eq!(
                serde_json::to_value(attempts).expect("attempt facts"),
                json!([
                    {"kind":"attempt-outcome", "attempt":"operation-1",
                     "outcome":"successful", "observation":0},
                    {"kind":"attempt-outcome", "attempt":"operation-2", "retry_of":"operation-1",
                     "outcome":"successful", "observation":2},
                    {"kind":"attempt-outcome", "attempt":"comp-1", "registration":"registration-1",
                     "outcome":"successful", "observation":4},
                    {"kind":"attempt-outcome", "attempt":"comp-2", "registration":"registration-1",
                     "retry_of":"comp-1", "outcome":"successful", "observation":5}
                ])
            );
            let successful_forward: Vec<_> = assessed
                .facts()
                .iter()
                .filter_map(|fact| match fact {
                    RecordingFact::AttemptOutcome {
                        attempt,
                        registration: None,
                        outcome,
                        ..
                    } if outcome == "successful" => Some(attempt),
                    _ => None,
                })
                .collect();
            let effects: Vec<_> = run["observations"]
                .as_array()
                .expect("observations")
                .iter()
                .filter(|row| row["kind"] == "effect")
                .collect();
            assert_eq!(effects.len(), 2);
            assert_eq!(successful_forward.len(), 2);
            for (index, effect) in effects.iter().enumerate() {
                assert_eq!(&effect["keys"]["attempt"], successful_forward[index]);
                assert_eq!(
                    effect["keys"]["business_effect"],
                    json!(format!("effect-{}", index + 1))
                );
                assert_eq!(effect["keys"]["registration"], "registration-1");
                assert_eq!(effect["occurrence"], json!({"path":[], "ordinal":0}));
            }
            let duplicates: Vec<_> = assessed
                .facts()
                .iter()
                .filter_map(|fact| match fact {
                    RecordingFact::DuplicateBusinessEffect {
                        registration,
                        occurrence,
                        business_effect_keys,
                        value,
                        ..
                    } => Some((registration, occurrence, business_effect_keys, value)),
                    _ => None,
                })
                .collect();
            assert_eq!(duplicates.len(), 1, "{:#?}", assessed.facts());
            let (registration, occurrence, keys, value) = duplicates[0];
            assert_eq!(registration, &Some(json!("registration-1")));
            assert_eq!(occurrence.instance, workflow_key());
            assert_eq!(occurrence.node, "Pay::Main::Paid");
            assert_eq!(occurrence.path, json!([]));
            assert_eq!(occurrence.ordinal, 0);
            assert_eq!(keys, &vec![json!("effect-1"), json!("effect-2")]);
            assert_eq!(value, "duplicate");
            let recoveries: Vec<_> = assessed
                .facts()
                .iter()
                .filter(|fact| matches!(fact, RecordingFact::Recovery { .. }))
                .collect();
            assert_eq!(
                serde_json::to_value(recoveries).expect("recovery facts"),
                json!([
                    {"kind":"recovery", "registration":"registration-1",
                     "outcome":"successful", "observation":6}
                ])
            );
        },
    );
}

/// Trace: FR-894-AC-4, TC-2528.
#[trace("TC-2528", "FR-894-AC-4")]
#[test]
fn distinct_effect_occurrences_and_repeated_effect_keys_are_not_duplicates() {
    let mut second_occurrence = paid_effect_at("effect-2", "operation-2", 1);
    second_occurrence["keys"]["registration"] = json!("registration-2");
    let distinct = assess_paid(json!([
        paid_effect_at("effect-1", "operation-1", 0),
        second_occurrence
    ]));
    assert!(!distinct
        .facts()
        .iter()
        .any(|fact| matches!(fact, RecordingFact::DuplicateBusinessEffect { .. })));

    let repeated_effect = paid_effect("effect-replayed", "operation-replayed");
    let replayed = assess_paid(json!([repeated_effect.clone(), repeated_effect]));
    assert!(!replayed
        .facts()
        .iter()
        .any(|fact| matches!(fact, RecordingFact::DuplicateBusinessEffect { .. })));
    assert_eq!(
        replayed
            .facts()
            .iter()
            .filter(|fact| matches!(fact, RecordingFact::ReplayedObservation { .. }))
            .count(),
        1,
        "{:#?}",
        replayed.facts()
    );
}

/// Trace: FR-894-AC-5, TC-2529.
#[trace("TC-2529", "FR-894-AC-5", "FR-990-AC-16")]
#[test]
fn v1_protocol_017_duplicate_delivery_is_classified_against_the_channel_premise() {
    let admitted = assess_duplicate_delivery("at-least-once");
    assert!(admitted.facts().iter().any(|fact| matches!(
        fact,
        RecordingFact::DuplicateDelivery {
            channel,
            delivery_keys,
            value,
            ..
        } if channel == "Order" && delivery_keys == &vec![json!("d-0"), json!("d-1")] && value == "duplicate"
    )));
    assert!(admitted.obligations().iter().any(|entry| {
        entry.obligation.kind == "channel-premise"
            && entry.obligation.node.as_deref() == Some("Order")
            && entry.verdict == RecordingVerdict::Pending
    }));
    let serialized = serde_json::to_value(&admitted).expect("assessment serializes");
    let channel = serialized["obligations"]
        .as_array()
        .expect("obligations")
        .iter()
        .find(|entry| entry["obligation"]["kind"] == "channel-premise")
        .expect("channel premise");
    assert_eq!(channel["witness"], json!([]));

    let refused = assess_duplicate_delivery("exactly-once-premise");
    assert!(refused
        .facts()
        .iter()
        .any(|fact| matches!(fact, RecordingFact::DuplicateDelivery { .. })));
    assert!(refused.obligations().iter().any(|entry| {
        entry.obligation.kind == "channel-premise"
            && entry.obligation.node.as_deref() == Some("Order")
            && entry.verdict == RecordingVerdict::Violated
            && entry.cause
                == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Duplicated)
    }));
}

/// Trace: FR-895-AC-1.
#[trace("FR-895-AC-1")]
#[test]
fn a_closed_empty_recording_reports_static_causal_edges_as_missing() {
    let package = protocol();
    let run = json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Flow",
        "observations": [],
        "local_order": {},
        "correlations": [],
        "closure": {"state": "closed", "premises": [
            {"kind":"execution", "node":"Flow::Done"},
            {"kind":"branch", "node":"Flow::Main::Decide::no"},
            {"kind":"branch", "node":"Flow::Main::Decide::yes"}
        ]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("empty recording remains assessable");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "causal-edge"
                && entry.verdict == RecordingVerdict::Violated
                && entry.cause
                    == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Missing)
                && entry.witness.is_empty()
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// Trace: FR-895-AC-6.
#[trace("FR-895-AC-6")]
#[test]
fn compensation_windows_are_assessed_for_each_instance() {
    let source = crate::protocol_compensation::pay("true")
        .replace("within [0, 10]", "within [0, 120]")
        .replace("on origin", "on each (trigger: M::Cell)");
    let package = crate::fill::package(&source);
    let mut first = compensation_attempt("comp-1", "successful", None);
    first["instance"] = json!(workflow_key());
    first["clocks"] = json!({"c": 10});
    let mut second = compensation_attempt("comp-2", "successful", None);
    second["instance"] = json!(second_workflow_key());
    second["clocks"] = json!({"c": 130});
    let mut run = paid_recording(json!([first, second]));
    run.as_object_mut().unwrap().remove("execution_instance");
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        None,
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    let windows = assessed
        .obligations()
        .iter()
        .filter(|entry| entry.obligation.kind == "window")
        .collect::<Vec<_>>();
    assert!(
        windows.iter().any(|entry| {
            entry.obligation.instance.as_ref() == Some(&workflow_key())
                && entry.verdict == RecordingVerdict::Satisfied
        }),
        "{windows:#?}"
    );
    assert!(
        windows.iter().any(|entry| {
            entry.obligation.instance.as_ref() == Some(&second_workflow_key())
                && entry.verdict == RecordingVerdict::Violated
        }),
        "{windows:#?}"
    );
}

/// Trace: FR-895-AC-48.
#[trace("FR-895-AC-48")]
#[test]
fn v1_protocol_022_open_untriggered_compensation_awaits_attempt_but_closed_is_satisfied() {
    let package = paid_protocol();
    let open = paid_recording(json!([paid_effect("effect-1", "operation-1")]));
    let assessed_open = assess_recording(
        &package,
        open.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable open paid recording");
    assert!(
        assessed_open.obligations().iter().any(|entry| {
            entry.obligation.kind == "compensation"
                && entry.verdict == RecordingVerdict::Pending
                && entry.awaiting == ["compensation-effect".to_owned()]
                && entry.witness == [0]
        }),
        "{:#?}",
        assessed_open.obligations()
    );

    let mut closed = open;
    closed["closure"]["state"] = json!("closed");
    closed["closure"]["premises"] = json!([
        {"kind":"execution", "node":"Pay::Done"},
        {"kind":"workflow", "node":"Pay::Main::Paid"}
    ]);
    let assessed = assess_recording(
        &package,
        closed.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable paid recording");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "compensation"
                && entry.obligation.instance.as_ref() == Some(&workflow_key())
                && entry.verdict == RecordingVerdict::Satisfied
                && entry.cause.is_none()
                && entry.awaiting.is_empty()
                && entry.witness == [0]
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// FR-895-AC-49 and FR-895-AC-50: ordering and retry bounds stay separate.
#[trace(
    "FSpec-FR-057-AC-9",
    "FR-895-AC-48",
    "FR-895-AC-49",
    "FR-895-AC-50",
    "FR-990-AC-15",
    "FSpec-FR-059-AC-10"
)]
#[test]
fn v1_protocol_021_compensation_entries_publish_ordered_violations_and_retry_cause() {
    let source = PAY.replace("attempts 2 of Attempt;", "attempts 1 of Attempt;");
    with_paid_recoveries(
        &source,
        &[FinalCheckpoint::Recovered, FinalCheckpoint::Unrecovered],
        |package, recoveries| {
            let recovery = recoveries[0].clone();
            let failed_recovery = recoveries[1].clone();
            let replay = paid_recording(json!([
                paid_effect("effect-0", "operation-0"),
                compensation_attempt("comp-0", "successful", None),
                compensation_attempt("comp-0", "successful", None),
                recovery.clone()
            ]));
            let replay_assessed = assess_recording(
                package,
                replay.to_string().as_bytes(),
                Some(&workflow_key()),
                None,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("equal replay");
            let replay_entry = replay_assessed
                .obligations()
                .iter()
                .find(|entry| entry.obligation.kind == "compensation")
                .expect("registration obligation");
            assert_eq!(replay_entry.verdict, RecordingVerdict::Satisfied);
            assert_eq!(replay_entry.witness, [0, 1, 3]);

            let retry = paid_recording(json!([
                paid_effect("effect-1", "operation-1"),
                compensation_attempt("comp-1", "failed", None),
                compensation_attempt("comp-2", "timed-out", Some("comp-1")),
                failed_recovery.clone()
            ]));
            let retry_assessed = assess_recording(
                package,
                retry.to_string().as_bytes(),
                Some(&workflow_key()),
                None,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("readable retry run");
            let retry_entry = retry_assessed
                .obligations()
                .iter()
                .find(|entry| entry.obligation.kind == "compensation")
                .expect("registration obligation");
            assert_eq!(retry_entry.verdict, RecordingVerdict::Violated);
            assert_eq!(
                retry_entry.cause,
                Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Unexpected)
            );
            assert_eq!(retry_entry.violations, ["retry-bound-exceeded".to_owned()]);
            assert_eq!(retry_entry.witness, [0, 1, 2, 3]);

            let before_effect = paid_recording(json!([
                compensation_attempt("comp-before", "successful", None),
                paid_effect("effect-2", "operation-2"),
                recovery.clone()
            ]));
            let before_assessed = assess_recording(
                package,
                before_effect.to_string().as_bytes(),
                Some(&workflow_key()),
                None,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("readable ordering violation");
            let before_entry = before_assessed
                .obligations()
                .iter()
                .find(|entry| entry.obligation.kind == "compensation")
                .expect("registration obligation");
            assert_eq!(before_entry.verdict, RecordingVerdict::Violated);
            assert_eq!(
                before_entry.cause,
                Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Misordered)
            );
            assert_eq!(
                before_entry.violations,
                ["compensation-before-forward-effect".to_owned()]
            );
            assert_eq!(before_entry.witness, [1, 0, 2]);

            let mut missing_recovery = paid_recording(json!([
                paid_effect("effect-3", "operation-3"),
                compensation_attempt("comp-3", "successful", None)
            ]));
            missing_recovery["closure"]["state"] = json!("closed");
            missing_recovery["closure"]["premises"] = json!([
                {"kind":"execution", "node":"Pay::Done"},
                {"kind":"workflow", "node":"Pay::Main::Paid"}
            ]);
            let missing_assessed = assess_recording(
                package,
                missing_recovery.to_string().as_bytes(),
                Some(&workflow_key()),
                None,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("closed compensation attempt missing recovery");
            let missing_entry = missing_assessed
                .obligations()
                .iter()
                .find(|entry| entry.obligation.kind == "compensation")
                .expect("registration obligation");
            assert_eq!(missing_entry.verdict, RecordingVerdict::Violated);
            assert_eq!(
                missing_entry.cause,
                Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Missing)
            );
            assert!(missing_entry.awaiting.is_empty());

            let commit_source = crate::protocol_compensation::pay("true")
            .replace("commit never;", "commit Main::Committed;")
            .replace(
                "event Fail by w as (failed: Boolean) { true };",
                "commit Committed by w as (ok: M::Cell) { true }; event Fail by w as (failed: Boolean) { true };",
            );
            let commit_package = crate::fill::package(&commit_source);
            let ordered_violations = json!({
                "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Pay",
                "observations":[
                    {"kind":"commit","node":"Pay::Main::Committed","role":"w","instance": workflow_key(),"keys":{}},
                    compensation_attempt("attempt-ordered", "successful", None),
                    paid_effect("effect-ordered", "operation-ordered")
                ],
                "local_order":{"w":[0,1,2]}, "correlations":[],
                "closure":{"state":"open","premises":[]}
            });
            let assessed = assess_recording(
                &commit_package,
                ordered_violations.to_string().as_bytes(),
                Some(&workflow_key()),
                None,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("three compensation ordering violations are assessed");
            let entry = assessed
                .obligations()
                .iter()
                .find(|entry| entry.obligation.kind == "compensation")
                .expect("one compensation obligation");
            assert_eq!(
                entry.violations,
                [
                    "registration-after-commit".to_owned(),
                    "compensation-before-forward-effect".to_owned(),
                    "compensation-after-commit".to_owned(),
                ]
            );
            assert_eq!(
                entry.cause,
                Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Misordered)
            );
            let item = global_pay_item("v1-prot-021-ordering", &commit_source, ordered_violations);
            assert_eq!(
                crate::analyze_cli_support::label(&item),
                "declined",
                "{item}"
            );
            assert_eq!(
                item["record"]["cause"]["kind"], "incomplete-input",
                "{item}"
            );
            for member in ["global", "counterexample", "instance_recovery", "replay"] {
                assert!(
                    item.get(member).is_none(),
                    "declined item omits {member}: {item}"
                );
            }
            let published = item["obligations"]
                .as_array()
                .unwrap_or_else(|| panic!("public recording obligations: {item}"))
                .iter()
                .find(|row| row["obligation"]["kind"] == "compensation")
                .unwrap_or_else(|| panic!("public compensation row: {item}"));
            assert_eq!(published["verdict"], "violated", "{item}");
            assert_eq!(published["cause"], "misordered", "{item}");
            assert_eq!(
                published["violations"],
                json!([
                    "registration-after-commit",
                    "compensation-before-forward-effect",
                    "compensation-after-commit"
                ]),
                "{item}"
            );
            assert_eq!(published["witness"], json!([2, 1, 0]), "{item}");

            let awaiting_commit = paid_recording(json!([
                paid_effect("effect-pending", "operation-pending"),
                compensation_attempt("attempt-pending", "successful", None)
            ]));
            let item = global_pay_item(
                "v1-prot-022-awaiting-commit",
                &commit_source,
                awaiting_commit,
            );
            assert_eq!(
                crate::analyze_cli_support::label(&item),
                "declined",
                "{item}"
            );
            assert_eq!(
                item["record"]["cause"]["kind"], "incomplete-input",
                "{item}"
            );
            for member in ["global", "counterexample", "instance_recovery", "replay"] {
                assert!(
                    item.get(member).is_none(),
                    "declined item omits {member}: {item}"
                );
            }
            let pending = item["obligations"]
                .as_array()
                .unwrap_or_else(|| panic!("public recording obligations: {item}"))
                .iter()
                .find(|row| row["obligation"]["kind"] == "compensation")
                .unwrap_or_else(|| panic!("public compensation row: {item}"));
            assert_eq!(pending["verdict"], "pending", "{item}");
            assert_eq!(pending["awaiting"], json!(["commit"]), "{item}");
        },
    );
}

/// FR-895-AC-47: a registration key identifies one complete forward binding.
#[trace("FR-895-AC-47")]
#[test]
fn conflicting_registration_binding_is_refused_before_assessment() {
    let package = paid_protocol();
    let mut second = paid_effect_at("effect-2", "operation-2", 1);
    second["keys"]["registration"] = json!("registration-1");
    let run = paid_recording(json!([
        paid_effect_at("effect-1", "operation-1", 0),
        second
    ]));

    let refusal = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("a registration cannot bind two forward effect occurrences");
    assert_eq!(refusal.cause(), "invalid-value");
    assert_eq!(refusal.position(), Some(1));
    assert!(refusal.to_string().contains("registration key"));
}

/// FR-895-AC-47 / FR-895-AC-49: a closed attempted recovery requires a forward effect.
#[trace("FR-895-AC-47", "FR-895-AC-49")]
#[test]
fn closed_compensation_without_forward_effect_is_misordered() {
    let source = PAY.replace("attempts 2 of Attempt;", "attempts 1 of Attempt;");
    with_paid_recoveries(
        &source,
        &[FinalCheckpoint::Recovered],
        |package, recoveries| {
            let recovery = recoveries[0].clone();
            let mut run = paid_recording(json!([
                compensation_attempt("comp-1", "successful", None),
                recovery.clone()
            ]));
            run["closure"]["state"] = json!("closed");
            run["closure"]["premises"] = json!([
                {"kind":"execution", "node":"Pay::Done"}
            ]);

            let assessed = assess_recording(
                package,
                run.to_string().as_bytes(),
                Some(&workflow_key()),
                None,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("readable closed recording");
            let entry = assessed
                .obligations()
                .iter()
                .find(|entry| entry.obligation.kind == "compensation")
                .expect("compensation entry");
            assert_eq!(entry.verdict, RecordingVerdict::Violated);
            assert_eq!(
                entry.cause,
                Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Misordered)
            );
            assert_eq!(
                entry.violations,
                ["compensation-before-forward-effect".to_owned()]
            );
        },
    );
}

/// Trace: closed-path reachability.
#[trace("FR-895-AC-1")]
#[test]
fn an_unregistered_compensation_is_not_required_when_its_effect_was_not_observed() {
    let package = paid_protocol();
    let run = paid_recording(json!([]));
    let mut closed = run;
    closed["closure"]["state"] = json!("closed");
    closed["closure"]["premises"] = json!([{"kind":"execution", "node":"Pay::Done"}]);
    let assessed = assess_recording(
        &package,
        closed.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable paid recording");
    assert!(!assessed
        .obligations()
        .iter()
        .any(|entry| entry.obligation.kind == "compensation"));
}

/// Trace: FR-895-AC-2.
#[trace("FR-895-AC-2", "FR-895-AC-47")]
#[test]
fn compensation_order_uses_local_order_when_observation_array_is_reversed() {
    let source = PAY.replace("attempts 2 of Attempt;", "attempts 1 of Attempt;");
    with_paid_recoveries(
        &source,
        &[FinalCheckpoint::Recovered],
        |package, recoveries| {
            let recovery = recoveries[0].clone();
            let run = json!({
                "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
                "protocol": "Pay",
                "observations": [
                    recovery.clone(),
                    compensation_attempt("comp-1", "successful", None),
                    paid_effect("effect-1", "attempt-1")
                ],
                "local_order": {"w": [2, 1, 0]},
                "correlations": [],
                "closure": {"state": "open", "premises": []}
            });
            let assessed = assess_recording(
                package,
                run.to_string().as_bytes(),
                Some(&workflow_key()),
                None,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("readable run");
            assert!(
                assessed.obligations().iter().any(|entry| {
                    entry.obligation.kind == "compensation"
                        && entry.verdict == RecordingVerdict::Satisfied
                        && entry.witness == [2, 0, 1]
                }),
                "{:#?}",
                assessed.obligations()
            );
        },
    );
}

#[trace("FR-895-AC-47", "FR-895-AC-51", "FR-990-AC-17")]
#[test]
fn compensation_witness_merges_attempts_and_recoveries_between_effect_and_selected_commit() {
    let source = PAY.replace("commit never;", "commit Main::Committed;")
        .replace(
            "event Fail by w as (failed: Boolean) { true };",
            "event Fail by w as (failed: Boolean) { true }; commit Committed by w as (ok: M::Cell) { true };",
        );
    with_paid_recoveries(
        &source,
        &[FinalCheckpoint::Recovered],
        |package, recoveries| {
            let recovery = recoveries[0].clone();
            let first = compensation_attempt("comp-1", "failed", None);
            let completion = recovery.clone();
            let observations = json!([
                paid_effect("effect-1", "operation-1"),
                first.clone(),
                completion.clone(),
                compensation_attempt("comp-2", "successful", Some("comp-1")),
                first,
                completion,
                {"kind":"commit","node":"Pay::Main::Committed","role":"w",
                 "instance": workflow_key(),"keys":{}}
            ]);
            let original = paid_recording(observations.clone());
            for (run, expected, outcomes) in [
                (
                    original,
                    vec![0, 1, 2, 3, 6],
                    json!([
                        {"observation":1,"outcome":"failed"},
                        {"observation":3,"outcome":"successful"}
                    ]),
                ),
                (
                    {
                        let permutation = [6, 2, 3, 0, 1, 4, 5];
                        let reordered: Vec<_> = permutation
                            .iter()
                            .map(|index| observations[*index].clone())
                            .collect();
                        let mut run = paid_recording(json!(reordered));
                        run["local_order"]["w"] = json!([3, 4, 1, 2, 5, 6, 0]);
                        run
                    },
                    vec![3, 1, 2, 4, 0],
                    json!([
                        {"observation":2,"outcome":"successful"},
                        {"observation":4,"outcome":"failed"}
                    ]),
                ),
            ] {
                let assessment = assess_recording(
                    package,
                    run.to_string().as_bytes(),
                    Some(&workflow_key()),
                    None,
                    &mut crate::route::TestRoot::new().exec(),
                )
                .expect("recording");
                let entry = assessment
                    .obligations()
                    .iter()
                    .find(|entry| entry.obligation.kind == "compensation")
                    .expect("compensation row");
                assert_eq!(entry.witness, expected);
                assert_eq!(entry.verdict, RecordingVerdict::Satisfied);
                let direct = serde_json::to_value(entry).expect("direct compensation row");
                assert_eq!(direct["attempt_outcomes"], outcomes);
                let mut labels: Vec<_> = assessment
                    .facts()
                    .iter()
                    .filter_map(|fact| match fact {
                        RecordingFact::AttemptOutcome { outcome, .. } => Some(outcome.as_str()),
                        _ => None,
                    })
                    .collect();
                labels.sort_unstable();
                assert_eq!(labels, ["failed", "failed", "successful"]);
            }
        },
    );
}

#[trace("FR-990-AC-17")]
#[test]
fn direct_compensation_without_attempts_keeps_the_empty_attempt_array() {
    let assessment = assess_paid(json!([paid_effect("effect-1", "operation-1")]));
    let mut compensation_count = 0;
    for entry in assessment.obligations() {
        let direct = serde_json::to_value(entry).expect("direct obligation");
        if entry.obligation.kind == "compensation" {
            compensation_count += 1;
            assert_eq!(entry.attempt_outcomes.as_deref(), Some([].as_slice()));
            assert_eq!(direct["attempt_outcomes"], json!([]));
        } else {
            assert!(entry.attempt_outcomes.is_none());
            assert!(direct.get("attempt_outcomes").is_none());
        }
    }
    assert_eq!(compensation_count, 1);
}

#[trace("FR-895-AC-53", "FR-990-AC-17")]
#[test]
fn compensation_attempts_require_the_original_closed_outcome_label() {
    let package = paid_protocol();
    for outcome in ["successful", "failed", "timed-out", "pending"] {
        let run = paid_recording(json!([compensation_attempt("comp-1", outcome, None)]));
        let assessment = assess_recording(
            &package,
            run.to_string().as_bytes(),
            Some(&workflow_key()),
            None,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("admitted FR-236 attempt label");
        let entry = assessment
            .obligations()
            .iter()
            .find(|entry| entry.obligation.kind == "compensation")
            .expect("compensation row");
        let direct = serde_json::to_value(entry).expect("original attempt evidence");
        assert_eq!(
            direct["attempt_outcomes"],
            json!([{"observation":0,"outcome":outcome}])
        );
    }
    for (label, expected_cause) in [
        (None, "missing-member"),
        (Some("recovered"), "invalid-value"),
        (Some("Successful"), "invalid-value"),
        (Some(""), "invalid-value"),
    ] {
        let mut attempt = compensation_attempt("comp-1", "failed", None);
        if let Some(label) = label {
            attempt["outcome"] = json!(label);
        } else {
            attempt.as_object_mut().expect("attempt").remove("outcome");
        }
        let run = paid_recording(json!([attempt]));
        let refusal = assess_recording(
            &package,
            run.to_string().as_bytes(),
            Some(&workflow_key()),
            None,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect_err("invalid original attempt label");
        assert_eq!(
            refusal.code(),
            filament_semantic_value::catalog::CatalogCode::new(
                "invalid_runtime_input",
                expected_cause
            )
        );
        assert_eq!(refusal.cause(), expected_cause);
        assert_eq!(refusal.position(), Some(0));
    }
}

/// Trace: FR-895-AC-1.
#[trace("FR-895-AC-1")]
#[test]
fn channel_delivery_minimum_and_capacity_are_assessed() {
    let base = crate::analyze_cli_support::order_protocol(true);
    let package = crate::litmus::package_called("analysis-unit", &base);
    let send_only = json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Flow",
        "observations": [{"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer",
            "instance": workflow_key(), "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":true}}],
        "local_order": {"Buyer":[0]}, "correlations": [],
        "closure": {"state":"closed", "premises":[
            {"kind":"execution", "node":"Flow::Done"},
            {"kind":"branch", "node":"Flow::Main::Decide::no"},
            {"kind":"branch", "node":"Flow::Main::Decide::yes"}
        ]}
    });
    let assessed = assess_recording(
        &package,
        send_only.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "channel-premise"
                && entry.obligation.node.as_deref() == Some("Order")
                && entry.verdict == RecordingVerdict::Violated
                && entry.cause
                    == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Missing)
        }),
        "{:#?}",
        assessed.obligations()
    );

    let zero_capacity = base.replace("capacity 4", "capacity 0");
    let package = crate::litmus::package_called("analysis-unit", &zero_capacity);
    let open = send_only.clone().to_string().replace("closed", "open");
    let assessed = assess_recording(
        &package,
        open.as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "channel-premise"
                && entry.obligation.node.as_deref() == Some("Order")
                && entry.verdict == RecordingVerdict::Violated
                && entry.cause
                    == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Unexpected)
        }),
        "{:#?}",
        assessed.obligations()
    );

    let loss_source = base
        .replace("capacity 4", "capacity 1")
        .replace("overflow reject", "overflow loss new");
    let package = crate::litmus::package_called("analysis-unit", &loss_source);
    let lossy = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Flow",
        "observations":[
            {"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer", "instance": workflow_key(), "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":true}},
            {"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer", "instance": workflow_key(), "keys":{"message":"m-2", "delivery":"d-2"}, "record":{"ok":true}},
            {"kind":"receive", "node":"Flow::Main::Got", "role":"Seller", "instance": workflow_key(), "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":true}}
        ],
        "local_order":{"Buyer":[0,1], "Seller":[2]},
        "correlations":[{"send":0,"receive":2}],
        "closure":{"state":"closed", "premises":[
            {"kind":"execution", "node":"Flow::Done"},
            {"kind":"branch", "node":"Flow::Main::Decide::no"},
            {"kind":"branch", "node":"Flow::Main::Decide::yes"}
        ]}
    });
    let assessed = assess_recording(
        &package,
        lossy.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "channel-premise"
                && entry.obligation.node.as_deref() == Some("Order")
                && entry.verdict == RecordingVerdict::Violated
                && entry.cause
                    == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Missing)
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// FSpec FR-059-AC-14: cross-channel correlations are decided before
/// occupancy-dependent channel rows.
#[trace("FSpec-FR-059-AC-14")]
#[test]
fn a_receive_correlated_to_a_send_on_another_channel_is_wrongly_correlated() {
    let package = told_protocol();
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Flow",
        "observations":[
            {"kind":"send", "node":"Flow::Main::Decide::yes::Ship::Told", "role":"Seller",
             "instance": workflow_key(),
             "keys":{"message":"m-1","delivery":"d-1"}, "record":{"ok":true}},
            {"kind":"receive", "node":"Flow::Main::Got", "role":"Seller",
             "instance": workflow_key(),
             "keys":{"message":"m-1","delivery":"d-1"}, "record":{"ok":true}}
        ],
        "local_order":{"Seller":[0,1]}, "correlations":[{"send":0,"receive":1}],
        "closure":{"state":"open","premises":[]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the cross-channel correlation is a conformance violation");
    assert!(assessed.obligations().iter().any(|entry| {
        entry.obligation.kind == "channel-premise"
            && entry.obligation.node.as_deref() == Some("Order")
            && entry.verdict == RecordingVerdict::Violated
            && entry.cause
                == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::WronglyCorrelated)
            && entry.witness == [1, 0]
    }), "{:#?}", assessed.obligations());
}

/// Trace: control obligations.
#[trace("FR-895-AC-1")]
#[test]
fn repeat_control_reports_a_run_over_its_checked_maximum() {
    let package = crate::fill::package(&crate::protocol_compensation::twice());
    let effect = |identity: &str, ordinal: u64| {
        json!({
            "kind":"effect", "node":"Pay::Main::Loop::Body::Paid", "role":"w",
            "instance": workflow_key(), "keys":{"business_effect":identity, "attempt":identity,
                "registration":format!("reg-{ordinal}")},
            "occurrence":{"path":[], "ordinal":ordinal}
        })
    };
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Pay",
        "observations":[effect("effect-0",0), effect("effect-1",1), effect("effect-2",2)],
        "local_order":{"w":[0,1,2]}, "correlations":[],
        "closure":{"state":"closed", "premises":[
            {"kind":"execution", "node":"Pay::Done"},
            {"kind":"workflow", "node":"Pay::Main::Loop::Body::Paid"}
        ]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "control"
                && entry.obligation.node.as_deref() == Some("Pay::Main::Loop")
                && entry.verdict == RecordingVerdict::Violated
                && entry.cause
                    == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Duplicated)
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// Trace: repeat bounds.
#[trace("FR-895-AC-1")]
#[test]
fn repeated_nodes_within_the_checked_repeat_bound_remain_enabled() {
    let package = crate::fill::package(&crate::protocol_compensation::twice());
    let effect = |identity: &str, ordinal: u64| {
        json!({
            "kind":"effect", "node":"Pay::Main::Loop::Body::Paid", "role":"w",
            "instance": workflow_key(), "keys":{"business_effect":identity, "attempt":identity,
                "registration":format!("reg-{ordinal}")},
            "occurrence":{"path":[], "ordinal":ordinal}
        })
    };
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Pay",
        "observations":[
            effect("effect-0", 0),
            effect("effect-1", 1)
        ],
        "local_order":{"w":[0,1]}, "correlations":[],
        "closure":{"state":"open", "premises":[]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert!(
        !assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "enabledness"
                && entry.obligation.node.as_deref() == Some("Pay::Main::Loop::Body::Paid")
                && entry.verdict == RecordingVerdict::Violated
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// Trace: repeated choice ambiguity.
#[trace("FR-895-AC-1")]
#[test]
fn mixed_cases_across_repeat_iterations_remain_pending() {
    let source = crate::protocol_compensation::twice().replace(
        "sequence Body { effect Paid of Main::C as (pd: M::Cell) { true }; event Fail by w as (failed: Boolean) { true }; }",
        "sequence Body { effect Paid of Main::C as (pd: M::Cell) { true }; event Fail by w as (failed: Boolean) { true }; choice Decide by w visible (failed) { case no when { not failed } sequence No { } case yes when { failed } sequence Yes { } } }",
    );
    let package = crate::fill::package(&source);
    let run = json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Pay",
        "observations": [
            {"kind":"case", "node":"Pay::Main::Loop::Body::Decide::no", "role":"w", "instance": workflow_key(), "keys":{}},
            {"kind":"case", "node":"Pay::Main::Loop::Body::Decide::yes", "role":"w", "instance": workflow_key(), "keys":{}}
        ],
        "local_order":{"w":[0,1]}, "correlations":[],
        "closure":{"state":"open", "premises":[]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert_ne!(
        assessed.global().label,
        "refuted",
        "{:#?}",
        assessed.obligations()
    );
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "control"
                && entry.obligation.node.as_deref() == Some("Pay::Main::Loop::Body::Decide")
                && entry.obligation.instance.as_ref() == Some(&workflow_key())
                && entry.verdict == RecordingVerdict::Pending
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// A replicated member's choice guard reads that same member's binder record.
#[trace("FR-895-AC-1")]
#[test]
fn fanout_choice_guard_uses_the_binder_for_its_role_instance() {
    let run_body = "sequence Main { event Ready by r as (ready: Boolean) { true }; choice Decide by r visible (ready) { case no when { not ready } sequence No { } case yes when { ready } sequence Yes { } } }";
    let source = crate::protocol_roles::unit(
        crate::protocol_roles::ORIGIN,
        &crate::protocol_roles::role(2, "workflow"),
        "",
        run_body,
    );
    let package = crate::fill::package(&source);
    let member = |identity: &str| json!({"authority":"test", "identity":identity});
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"R",
        "observations":[
            {"kind":"event", "node":"R::Main::Ready", "role":"r", "role_instance":member("cell-b"), "keys":{}, "record":false},
            {"kind":"event", "node":"R::Main::Ready", "role":"r", "role_instance":member("cell-a"), "keys":{}, "record":true},
            {"kind":"case", "node":"R::Main::Decide::yes", "role":"r", "role_instance":member("cell-b"), "keys":{}},
            {"kind":"case", "node":"R::Main::Decide::yes", "role":"r", "role_instance":member("cell-a"), "keys":{}}
        ],
        "local_order":{"r":[0,1,2,3]}, "correlations":[],
        "closure":{"state":"open", "premises":[]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable replicated-role choice observations");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "control"
                && entry.obligation.node.as_deref() == Some("R::Main::Decide")
                && entry.verdict == RecordingVerdict::Violated
                && entry.witness == [2, 3]
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// Repeated observations of the same case are assessed independently; a
/// later false guard must refute the choice even when its first guard held.
#[trace("FR-895-AC-1", "FR-990-AC-12", "FR-990-AC-13")]
#[test]
fn repeated_same_case_checks_each_guard_observation() {
    let mut source = crate::analyze_cli_support::order_protocol(true).replace(
        "run sequence Main {",
        "run sequence Main { repeat Loop by Seller visible () max 2 while { true } sequence Body {",
    );
    let finish = source.find("finish Done").expect("finish terminal");
    let body_close = source[..finish]
        .rfind(" }")
        .expect("the main sequence closes before finish");
    source.replace_range(
        body_close..body_close + 2,
        " } exhausted sequence Out { } }",
    );
    let package = crate::litmus::package_called("analysis-unit", &source);
    let mut run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Flow",
        "observations":[
            {"kind":"send", "node":"Flow::Main::Loop::Body::Placed", "role":"Buyer", "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":true}},
            {"kind":"receive", "node":"Flow::Main::Loop::Body::Got", "role":"Seller", "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":true}},
            {"kind":"case", "node":"Flow::Main::Loop::Body::Decide::yes", "role":"Seller", "keys":{}},
            {"kind":"send", "node":"Flow::Main::Loop::Body::Placed", "role":"Buyer", "keys":{"message":"m-2", "delivery":"d-2"}, "record":{"ok":false}},
            {"kind":"receive", "node":"Flow::Main::Loop::Body::Got", "role":"Seller", "keys":{"message":"m-2", "delivery":"d-2"}, "record":{"ok":false}},
            {"kind":"case", "node":"Flow::Main::Loop::Body::Decide::yes", "role":"Seller", "keys":{}}
        ],
        "local_order":{"Buyer":[0,3], "Seller":[1,2,4,5]},
        "correlations":[{"send":0,"receive":1}, {"send":3,"receive":4}],
        "closure":{"state":"open", "premises":[]}
    });
    for observation in run["observations"].as_array_mut().unwrap() {
        observation["instance"] = json!(workflow_key());
    }
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable repeated-choice recording");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "control"
                && entry.obligation.node.as_deref() == Some("Flow::Main::Loop::Body::Decide")
                && entry.verdict == RecordingVerdict::Violated
                && entry.witness.contains(&2)
                && entry.witness.contains(&5)
        }),
        "{:#?}",
        assessed.obligations()
    );
    let ws = crate::analyze_cli_support::Workspace::new("native-repeated-constraint-order");
    let mut run = run;
    run["identity"] = json!({"authority":"test","identity":"recording"});
    run = crate::recording_fixture::complete_litmus_origin_document(
        run,
        &source,
        "Flow",
        "cores",
        "core",
        serde_json::to_value(workflow_key()).expect("typed workflow key"),
        &[],
    )
    .expect("the repeated concrete actions have a genuine covering prefix");
    ws.write("recording.json", run.to_string().as_bytes());
    let path = crate::analyze_cli_support::litmus_request(
        &ws,
        &source,
        json!({"items":[crate::recording_fixture::complete_item(
            json!({"claim":"Flow","kind":"global-conformance","recording":{"authority":"test","identity":"recording"}}),
            crate::recording_fixture::litmus_root(&source, "Flow", "Core", "cores", "core"),
            serde_json::to_value(workflow_key()).expect("typed workflow key"),
            Some(crate::recording_fixture::litmus_subject(&source, "Flow", "cores", "core")))]}),
    );
    crate::recording_fixture::append_documents(&path, vec![json!({"file": "recording.json"})]);
    let result = crate::analyze_cli_support::analyze_under(&path, &[]);
    let item = result.item(0);
    assert_eq!(
        crate::analyze_cli_support::label(&item),
        assessed.global().label,
        "{}",
        result.document()
    );
    assert_eq!(item["global"]["complete"], assessed.global().complete);
    assert_eq!(
        item["counterexample"]["trace_position"],
        json!(assessed.trace_position())
    );
    let rows = item["obligations"]
        .as_array()
        .expect("native repeated obligations");
    let constraints: Vec<_> = rows
        .iter()
        .filter(|row| {
            row["obligation"]["kind"] == "constraint"
                && row["obligation"]["node"] == "Flow::Main::Loop::Body::Got"
        })
        .collect();
    assert_eq!(constraints.len(), 2);
    assert_eq!(constraints[0]["witness"], json!([1]));
    assert_eq!(constraints[1]["witness"], json!([4]));
    assert_eq!(item["record"]["obligations"], item["obligations"]);
}

/// Trace: control obligations.
#[trace("FR-895-AC-1")]
#[test]
fn parallel_join_obligation_reads_branch_closure_premises() {
    let source = crate::analyze_cli_support::order_protocol(false).replace(
        "run sequence Main {",
        "run sequence Main { parallel Both memory sc { branch left sequence Left { event L by Buyer as (l: Ack) { true }; } branch right sequence Right { event R by Seller as (r: Ack) { true }; } } join all [left, right];",
    );
    let package = crate::litmus::package_called("analysis-unit", &source);
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Flow",
        "observations":[
            {"kind":"event", "node":"Flow::Main::Both::left::Left::L", "role":"Buyer", "instance": workflow_key(), "keys":{}, "record":{"ok":true}},
            {"kind":"event", "node":"Flow::Main::Both::right::Right::R", "role":"Seller", "instance": workflow_key(), "keys":{}, "record":{"ok":true}}
        ],
        "local_order":{"Buyer":[0], "Seller":[1]}, "correlations":[],
        "closure":{"state":"closed", "premises":[
            {"kind":"execution", "node":"Flow::Done"},
            {"kind":"branch", "node":"Flow::Main::Both::left"},
            {"kind":"branch", "node":"Flow::Main::Both::right"}
        ]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "join"
                && entry.obligation.node.as_deref() == Some("Flow::Main::Both")
                && entry.verdict == RecordingVerdict::Satisfied
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// Trace: check control.
#[trace("FR-895-AC-1")]
#[test]
fn check_control_evaluates_its_checked_body_against_prior_recorded_state() {
    for (condition, expected) in [
        ("true", RecordingVerdict::Satisfied),
        ("false", RecordingVerdict::Violated),
    ] {
        let source = crate::protocol_compensation::pay("true").replace(
            "event Fail by w as (failed: Boolean) { true };",
            &format!("event Fail by w as (failed: Boolean) {{ true }}; check Gate using v {{ {condition} }};"),
        );
        let package = crate::fill::package(&source);
        let run = json!({
            "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Pay",
            "observations":[{"kind":"event", "node":"Pay::Main::Fail", "role":"w", "instance": workflow_key(), "keys":{}, "record":true}],
            "local_order":{"w":[0]}, "correlations":[],
            "closure":{"state":"open", "premises":[]}
        });
        let assessed = assess_recording(
            &package,
            run.to_string().as_bytes(),
            Some(&workflow_key()),
            None,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("readable run");
        assert!(
            assessed.obligations().iter().any(|entry| {
                entry.obligation.kind == "control"
                    && entry.obligation.node.as_deref() == Some("Pay::Main::Gate")
                    && entry.verdict == expected
            }),
            "{condition}: {:#?}",
            assessed.obligations()
        );
    }
}

/// Trace: join control.
#[trace("FR-895-AC-1")]
#[test]
fn predicate_join_evaluates_the_checked_function_over_branch_premises() {
    let source = crate::analyze_cli_support::order_protocol(false)
        .replace(
            "run sequence Main {",
            "run sequence Main { parallel Both memory sc { branch left sequence Left { event L by Buyer as (l: Ack) { true }; } branch right sequence Right { event R by Seller as (r: Ack) { true }; } } join predicate(both) [left, right] outstanding cancel;",
        );
    let source = format!(
        "function both using v(left: Boolean, right: Boolean): Boolean pure {{ left and right }}\n{source}"
    );
    let package = crate::litmus::package_called("analysis-unit", &source);
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Flow",
        "observations":[
            {"kind":"event", "node":"Flow::Main::Both::left::Left::L", "role":"Buyer", "instance": workflow_key(), "keys":{}, "record":{"ok":true}},
            {"kind":"event", "node":"Flow::Main::Both::right::Right::R", "role":"Seller", "instance": workflow_key(), "keys":{}, "record":{"ok":true}}
        ],
        "local_order":{"Buyer":[0], "Seller":[1]}, "correlations":[],
        "closure":{"state":"closed", "premises":[
            {"kind":"execution", "node":"Flow::Done"},
            {"kind":"branch", "node":"Flow::Main::Both::left"},
            {"kind":"branch", "node":"Flow::Main::Both::right"}
        ]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "join"
                && entry.obligation.node.as_deref() == Some("Flow::Main::Both")
                && entry.verdict == RecordingVerdict::Satisfied
        }),
        "{:#?}",
        assessed.obligations()
    );

    let mut incomplete = run;
    incomplete["closure"]["premises"] = json!([
        {"kind":"execution", "node":"Flow::Done"},
        {"kind":"branch", "node":"Flow::Main::Both::left"}
    ]);
    let refusal = assess_recording(
        &package,
        incomplete.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("omitted closure premise is refused");
    assert!(
        format!("{refusal}").contains("closure premise set"),
        "{refusal:?}"
    );
}

/// Trace: channel premises.
#[trace("FR-895-AC-1", "FSpec-FR-059-AC-14")]
#[test]
fn v1_protocol_017_fifo_channel_premise_detects_reversed_delivery_order() {
    let source = crate::analyze_cli_support::order_protocol(true)
        .replace("ordering unordered", "ordering fifo by (m: Ack) { m.ok }");
    let package = crate::litmus::package_called("analysis-unit", &source);
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Flow",
        "observations":[
            {"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer", "instance": workflow_key(), "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":true}},
            {"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer", "instance": workflow_key(), "keys":{"message":"m-2", "delivery":"d-2"}, "record":{"ok":true}},
            {"kind":"receive", "node":"Flow::Main::Got", "role":"Seller", "instance": workflow_key(), "keys":{"message":"m-2", "delivery":"d-2"}, "record":{"ok":true}},
            {"kind":"receive", "node":"Flow::Main::Got", "role":"Seller", "instance": workflow_key(), "keys":{"message":"m-1", "delivery":"d-1"}, "record":{"ok":true}}
        ],
        "local_order":{"Buyer":[0,1], "Seller":[2,3]},
        "correlations":[{"send":0,"receive":3}, {"send":1,"receive":2}],
        "closure":{"state":"open", "premises":[]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert!(
        assessed.obligations().iter().any(|entry| {
            entry.obligation.kind == "channel-premise"
                && entry.obligation.node.as_deref() == Some("Order")
                && entry.verdict == RecordingVerdict::Violated
                && entry.cause
                    == Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Misordered)
        }),
        "{:#?}",
        assessed.obligations()
    );
}

/// Trace: closure.
#[trace("FR-895-AC-3")]
#[test]
fn closure_workflow_premise_is_retained_as_recorded_fact() {
    let package = paid_protocol();
    let run = json!({
        "format":"filament.protocol-recording/1", "execution_instance": workflow_key(), "protocol":"Pay",
        "observations":[], "local_order":{}, "correlations":[],
        "closure":{"state":"open", "premises":[{"kind":"workflow", "node":"Pay::Main::Spend"}]}
    });
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    assert_eq!(assessed.closure().premises.len(), 1);
    assert_eq!(
        assessed.closure().premises[0].kind,
        fsl_analyze::protocol_analysis::recording::RecordingPremiseKind::Workflow
    );
    assert_eq!(assessed.closure().premises[0].node, "Pay::Main::Spend");
}

/// The order protocol requiring a guarded `on each` clause over `Ack` whose
/// guard is false on every recorded `Ack`, under a bounded profile.
fn inactive_requirement_protocol() -> fsl_package::CheckedPackage {
    let protocol = order_protocol(true).replacen(
        "run sequence Main {",
        "requires temporal NeverRefused;\nrun sequence Main {",
        1,
    );
    let clause = "temporal NeverRefused using ev over (a: Ack) clock \"events\" \
         on each (trigger: Ack) when (not trigger.ok) { always[0,0] holds(a.ok) }\n";
    crate::litmus::package_called_with_profiles(
        "analysis-unit",
        "profile ev = \"filament.temporal.event-position.false-extension/v1\";\n",
        &format!(
            "record Ack {{ ok: Boolean; }}\n{clause}{}",
            protocol.replacen("record Ack { ok: Boolean; }\n", "", 1)
        ),
    )
}

fn requirement_item(closure: &str) -> (RecordingVerdict, RecordingGlobalResult) {
    let package = inactive_requirement_protocol();
    let run = recording(
        complete_observations(),
        json!({"Buyer": [0], "Seller": [1, 2, 3]}),
        closure,
    );
    let assessed = assess_recording(
        &package,
        run.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("readable run");
    let verdict = assessed
        .obligations()
        .iter()
        .find(|entry| entry.obligation.kind == "requirement")
        .unwrap_or_else(|| panic!("a requirement obligation: {:#?}", assessed.obligations()))
        .verdict;
    (verdict, assessed.global().clone())
}

/// A requirement whose guard never holds creates no obligation: a closed
/// recording satisfies it, an open one leaves it pending.
#[trace("FR-895-AC-8")]
#[test]
fn an_inactive_requirement_is_satisfied_when_closed_and_pending_when_open() {
    let (verdict, global) = requirement_item("closed");
    assert_eq!(verdict, RecordingVerdict::Satisfied);
    assert_eq!(
        (global.label.as_str(), global.basis.as_str()),
        ("proved", "closed-scope")
    );
    assert!(global.complete && global.cause.is_none());

    let (verdict, global) = requirement_item("open");
    assert_eq!(verdict, RecordingVerdict::Pending);
    assert_eq!(
        (global.label.as_str(), global.basis.as_str()),
        ("inconclusive", "unsettled")
    );
    assert_eq!(global.cause.as_deref(), Some("open-history"));
    assert!(!global.complete);
}

#[trace("FR-990-AC-12", "FR-990-AC-13", "FR-990-AC-14", "FSpec-FR-059-AC-10")]
#[test]
fn v1_protocol_020_native_compensation_publication_retains_each_registration_key() {
    use crate::analyze_cli_support::{analyze, label, request_over, Workspace};

    let mut attempt_a = compensation_attempt("attempt-a", "successful", None);
    attempt_a["keys"]["registration"] = json!("z-first");
    attempt_a["clocks"] = json!({"c":130});
    let mut effect_b = paid_effect_at("effect-b", "charge-b", 1);
    effect_b["keys"]["registration"] = json!("a-later");
    let mut effect_a = paid_effect_at("effect-a", "charge-a", 2);
    effect_a["keys"]["registration"] = json!("z-first");
    let mut attempt_b = compensation_attempt("attempt-b", "successful", None);
    attempt_b["keys"]["registration"] = json!("a-later");
    attempt_b["clocks"] = json!({"c":1});
    // Effect collection sees group B before A; attempt collection must retain A's earlier position.
    let mut recording = paid_recording(json!([
        attempt_a,
        effect_b,
        effect_a.clone(),
        attempt_b,
        effect_a
    ]));
    recording["identity"] = json!({"authority":"test", "identity":"recording"});
    recording = crate::recording_fixture::complete_origin_document(
        recording,
        serde_json::to_value(workflow_key()).expect("typed workflow key"),
        &[],
    );
    let ws = Workspace::new("native-compensation-publication-order");
    ws.write("recording.json", recording.to_string().as_bytes());
    let body =
        crate::protocol_compensation::pay("true").replace("within [0, 10]", "within [0, 120]");
    let mut documents = crate::fill::documents();
    documents.start("s0", &[("c", 0)]);
    let snapshots: Vec<_> = documents.snapshots.into_values().collect();
    let path = request_over(
        &ws,
        &crate::fill::unit_text(&body),
        &crate::fill::document(),
        &snapshots,
        json!({"items":[crate::recording_fixture::complete_item(
            json!({"claim":"Pay", "kind":"global-conformance", "recording":{"authority":"test","identity":"recording"}}),
            crate::recording_fixture::fill_root(&body, "Pay", "c"),
            serde_json::to_value(workflow_key()).expect("typed workflow key"),
            Some(crate::recording_fixture::fill_subject(&body, "Pay", "cells", "c")))],
            "clocks":{"c":{"kind":"timed", "unit":"s"}}}),
    );
    crate::recording_fixture::append_documents(&path, vec![json!({"file": "recording.json"})]);
    let run = analyze(&path);
    let item = run.item(0);
    // The observed attempt precedes its forward effect, so no native prefix
    // covers this recording. Publication retains the raw ordering findings.
    assert_eq!(label(&item), "declined", "{}", run.document());
    assert_eq!(
        item["record"]["cause"]["kind"], "incomplete-input",
        "{item}"
    );
    for member in ["global", "counterexample", "instance_recovery", "replay"] {
        assert!(
            item.get(member).is_none(),
            "declined item omits {member}: {item}"
        );
    }
    let rows = item["obligations"]
        .as_array()
        .expect("real native obligations");
    let registrations: Vec<_> = rows
        .iter()
        .filter(|row| row["obligation"]["kind"] == "compensation")
        .collect();
    assert_eq!(registrations.len(), 2);
    assert_eq!(registrations[0]["witness"], json!([2, 0]));
    assert_eq!(registrations[1]["witness"], json!([1, 3]));
    let windows: Vec<_> = rows
        .iter()
        .filter(|row| row["obligation"]["kind"] == "window")
        .collect();
    assert_eq!(windows.len(), 2);
    assert_eq!(windows[0]["witness"], json!([0]));
    assert_eq!(windows[0]["verdict"], "violated");
    assert_eq!(windows[1]["witness"], json!([3]));
    assert_eq!(windows[1]["verdict"], "satisfied");
    assert_eq!(item["record"]["obligations"], item["obligations"]);
    let mut payload = recording;
    payload
        .as_object_mut()
        .expect("recording object")
        .remove("identity");
    let assessment = assess_recording(
        &crate::fill::package(&body),
        payload.to_string().as_bytes(),
        Some(&workflow_key()),
        None,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("same actual assessment before publication");
    assert_eq!(rows.len(), assessment.obligations().len());
    for (published, direct) in rows.iter().zip(assessment.obligations()) {
        let mut expected = serde_json::to_value(direct).expect("original raw obligation row");
        match direct.obligation.kind.as_str() {
            "causal-edge" => expected["obligation"]["kind"] = json!("causal-order"),
            "join" => expected["obligation"]["kind"] = json!("control"),
            _ => {}
        }
        expected["basis"] = json!("observed");
        assert_eq!(published, &expected);
    }
}

#[trace(
    "FR-990-AC-12",
    "FR-990-AC-13",
    "FR-990-AC-14",
    "FR-990-AC-16",
    "FR-895-AC-52",
    "FSpec-FR-059-AC-9"
)]
#[test]
fn v1_protocol_019_native_await_window_publication_retains_witnesses() {
    use crate::analyze_cli_support::{analyze, label, request_over, Workspace};
    let body = crate::protocol_replay_mode::await_protocol();
    let mut recording = crate::protocol_replay_mode::await_recording(&[
        "Start",
        "W1::Seen1",
        "W1::Seen1",
        "W1::Seen1",
        "End",
    ]);
    recording["closure"] = json!({"state":"open","premises":[]});
    recording["identity"] = json!({"authority":"test","identity":"recording"});
    recording = crate::recording_fixture::complete_origin_document(
        recording,
        serde_json::to_value(workflow_key()).expect("typed workflow key"),
        &[],
    );
    recording["observations"][1]["clocks"] = json!({"c":0});
    recording["observations"][2]["clocks"] = json!({"c":2});
    let ws = Workspace::new("native-await-publication-order");
    ws.write("recording.json", recording.to_string().as_bytes());
    let mut documents = crate::fill::documents();
    documents.start("s0", &[("c", 0)]);
    let snapshots: Vec<_> = documents.snapshots.into_values().collect();
    let path = request_over(
        &ws,
        &crate::fill::unit_text(&body),
        &crate::fill::document(),
        &snapshots,
        json!({"items":[crate::recording_fixture::complete_item(
            json!({"claim":"P","kind":"global-conformance","recording":{"authority":"test","identity":"recording"}}),
            crate::recording_fixture::fill_root(&body, "P", "c"),
            serde_json::to_value(workflow_key()).expect("typed workflow key"),
            Some(crate::recording_fixture::fill_subject(&body, "P", "cells", "c")))]}),
    );
    crate::recording_fixture::append_documents(&path, vec![json!({"file": "recording.json"})]);
    let result = analyze(&path);
    let item = result.item(0);
    // This one-shot await cannot cover three supplied Seen1 events. Its raw
    // clock findings remain public without claiming native conformance.
    assert_eq!(label(&item), "declined", "{}", result.document());
    assert_eq!(
        item["record"]["cause"]["kind"], "incomplete-input",
        "{item}"
    );
    for member in ["global", "counterexample", "instance_recovery", "replay"] {
        assert!(
            item.get(member).is_none(),
            "declined item omits {member}: {item}"
        );
    }
    let rows = item["obligations"]
        .as_array()
        .expect("native await obligations");
    let observed: Vec<_> = rows
        .iter()
        .filter(|row| {
            row["obligation"]["kind"] == "window" && row["obligation"]["node"] == "P::Main::W1"
        })
        .collect();
    assert_eq!(observed.len(), 3);
    assert_eq!(observed[0]["witness"], json!([1]));
    assert_eq!(observed[0]["verdict"], "satisfied");
    assert_eq!(observed[1]["witness"], json!([2]));
    assert_eq!(observed[1]["verdict"], "violated");
    assert_eq!(observed[1]["cause"], "unexpected");
    assert_eq!(observed[2]["witness"], json!([]));
    assert_eq!(observed[2]["verdict"], "pending");
    assert!(observed[2].get("cause").is_none());
    let absent = rows
        .iter()
        .find(|row| {
            row["obligation"]["kind"] == "window" && row["obligation"]["node"] == "P::Main::W2"
        })
        .expect("unobserved await window remains");
    assert_eq!(absent["witness"], json!([]));
    assert_eq!(absent["verdict"], "pending");
    assert_eq!(item["record"]["obligations"], item["obligations"]);
}
