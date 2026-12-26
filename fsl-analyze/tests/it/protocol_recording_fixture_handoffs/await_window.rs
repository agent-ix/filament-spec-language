// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine await continuations and original recording coverage.

use super::*;
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use fsl_analyze::protocol_analysis::recording::{
    recording_assessment_native, RecordingAssessment, RecordingCause, RecordingObligation,
    RecordingVerdict,
};
use fsl_foundation::WorkflowInstanceKey;
use fsl_replay::ConformanceRecoveryOutcome;

pub(super) const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t0 = "filament.temporal.timed/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/fill";
protocol P using pp over (k: M::Cell) on origin {
role w on M::Cell;
run sequence Main {
event Start by w as (st: Boolean) { true };
await W1 after Start using t0 clock "c" within [0,1]
match event Seen1 by w as (s1: Boolean) { true };
then sequence TW1 { } timeout sequence OW1 { }
event End by w as (en: Boolean) { true };
}
finish Done as (d: Boolean) { d };
}
"#;

/// Author only actual enabled steps; an internal Timeout adds no raw fact arm.
pub(super) fn checkpoint(system: &ProtocolSystem<'_, Sc>, matched: bool, closed: bool) -> Value {
    let bounds = native_fixture_bounds(system);
    let mut ctx = fsl_replay_spine::route::route_ctx(&bounds, crate::route::storage());
    let mut initial = system
        .try_initial(&mut ctx)
        .expect("the actual initial states")
        .into_iter()
        .enumerate();
    let (selector, mut state) = initial.next().expect("the genuine origin initial state");
    assert!(initial.next().is_none(), "one original initial selector");
    drop(initial);
    let mut prefix = Vec::new();
    let mut bindings = Vec::new();
    let mut observations = Vec::new();
    let mut thread = None;
    for (middle, node) in [
        (false, "P::Main::Start"),
        (true, "P::Main::W1::Seen1"),
        (false, "P::Main::End"),
    ] {
        let (step, next) = advance(system, &state, |step| {
            if middle && !matched {
                step.kind() == StepKind::Timeout
            } else {
                step.kind() == StepKind::Event
                    && matches!(step.binder_record(), Some(NativeValue::Boolean(true)))
            }
        });
        let actual_thread = step.thread().expect("actual original forward thread");
        if let Some(previous) = &thread {
            assert_eq!(
                actual_thread, previous,
                "the genuine same-thread continuation"
            );
        } else {
            thread = Some(actual_thread.clone());
        }
        if !middle || matched {
            let mut observation = authored_observation("event", node, json!({}));
            observation["record"] = json!(true);
            if middle {
                observation["clocks"] = json!({"c":1});
            }
            bindings.push(json!({"observation":observations.len(),"transition":prefix.len()}));
            observations.push(observation);
        }
        prefix.push(raw_step(system, &step, &next));
        state = next;
    }
    let count = observations.len();
    json!({"format":"filament.protocol-recording/1","protocol":"P",
        "identity":{"authority":"test","identity":"await-recording"},
        "execution_instance":{"authority":"test/workflow","kind":"workflow-instance","identity":EXECUTION_INSTANCE},
        "observations":observations,"local_order":{"w":(0..count).collect::<Vec<_>>()},
        "correlations":[],
        "closure":{"state":if closed {"closed"} else {"open"},"premises":if closed {
            json!([{"kind":"execution","node":"P::Done"}])
        } else {json!([])}},
        "lifecycle":{"initial_state":selector,"prefix":prefix,"bindings":bindings,
            "horizon":{"observations":count,"checkpoint":3}}})
}

fn assess(
    system: &ProtocolSystem<'_, Sc>,
    budget: &ReferenceBudget,
    cancel: &Cancel,
    recording: &Value,
) -> Arc<RecordingAssessment> {
    let selected =
        WorkflowInstanceKey::try_new("test/workflow".into(), EXECUTION_INSTANCE.to_vec()).unwrap();
    recording_assessment_native(
        system,
        &serde_json::to_vec(recording).unwrap(),
        &fsl_semantics::model::observation::DocumentRef {
            authority: "test".into(),
            identity: "await-recording".into(),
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
            form: "recording-await-fixture",
        },
    )
    .unwrap_or_else(|error| panic!("original await recording admission: {error}"))
}

fn window(assessment: &RecordingAssessment) -> &RecordingObligation {
    assessment
        .obligations()
        .iter()
        .find(|row| {
            row.obligation.kind == "window" && row.obligation.node.as_deref() == Some("P::Main::W1")
        })
        .expect("the actual declared await window")
}

fn assert_native_scope(assessment: &RecordingAssessment, route: &str, available: bool) {
    let native = assessment
        .native_facts()
        .expect("original recording native owner");
    assert!(
        native.evidence_refusal().is_none(),
        "{route}: {:?}",
        native.evidence_refusal()
    );
    assert!(
        native.owner_refusal().is_none(),
        "{route}: {:?}",
        native.owner_refusal()
    );
    assert!(
        native.prefix_refusal().is_none(),
        "{route}: {:?}",
        native.prefix_refusal()
    );
    if available {
        let summaries = native
            .instance_recovery()
            .expect("complete original coverage");
        assert_eq!(summaries.len(), 1, "{route}");
        assert_eq!(
            summaries[0].outcome,
            ConformanceRecoveryOutcome::Untriggered,
            "{route}"
        );
    } else {
        assert!(
            native.instance_recovery().is_none(),
            "{route}: incomplete native coverage"
        );
    }
}

#[test]
#[trace(
    "FSpec-FR-737-AC-10",
    "FSpec-FR-737-AC-11",
    "FR-895-AC-52",
    "FR-895-AC-60"
)]
fn genuine_source_and_package_await_matches_keep_independent_clock_findings() {
    with_fixture_routes_for(
        SOURCE,
        "P",
        FixtureModel::Fill,
        Some(("c", "s")),
        |route, _, system, budget, cancel, _| {
            for (reading, closed, expected, cause, witness) in [
                (Some(1), true, RecordingVerdict::Satisfied, None, vec![1]),
                (
                    Some(2),
                    true,
                    RecordingVerdict::Violated,
                    Some(RecordingCause::Unexpected),
                    vec![1],
                ),
                (None, false, RecordingVerdict::Pending, None, vec![]),
                (
                    None,
                    true,
                    RecordingVerdict::Violated,
                    Some(RecordingCause::Missing),
                    vec![],
                ),
            ] {
                let mut recording = checkpoint(system, true, closed);
                match reading {
                    Some(reading) => recording["observations"][1]["clocks"] = json!({"c":reading}),
                    None => {
                        recording["observations"][1]
                            .as_object_mut()
                            .unwrap()
                            .remove("clocks");
                    }
                }
                let assessed = assess(system, budget, cancel, &recording);
                let row = window(&assessed);
                assert_eq!(row.verdict, expected, "{route}");
                assert_eq!(row.cause, cause, "{route}");
                assert_eq!(row.witness, witness, "{route}");
                assert_native_scope(&assessed, route, true);
            }
        },
    );
}

#[test]
#[trace(
    "FSpec-FR-737-AC-10",
    "FSpec-FR-737-AC-11",
    "FR-895-AC-52",
    "FR-895-AC-60"
)]
fn genuine_source_and_package_await_timeout_requires_its_observed_continuation() {
    with_fixture_routes_for(
        SOURCE,
        "P",
        FixtureModel::Fill,
        Some(("c", "s")),
        |route, _, system, budget, cancel, _| {
            for closed in [false, true] {
                let recording = checkpoint(system, false, closed);
                assert_eq!(recording["observations"].as_array().unwrap().len(), 2);
                assert_eq!(
                    recording["lifecycle"]["prefix"].as_array().unwrap().len(),
                    3
                );
                let assessed = assess(system, budget, cancel, &recording);
                let row = window(&assessed);
                assert_eq!(
                    row.verdict,
                    if closed {
                        RecordingVerdict::Violated
                    } else {
                        RecordingVerdict::Pending
                    },
                    "{route}"
                );
                assert_eq!(
                    row.cause,
                    closed.then_some(RecordingCause::Missing),
                    "{route}"
                );
                assert!(row.witness.is_empty(), "{route}");
                assert_native_scope(&assessed, route, true);
            }
            // A genuine timeout with no later offered action does not establish
            // reverse coverage. The retained state is not a fabricated End.
            let mut no_continuation = checkpoint(system, false, false);
            no_continuation["observations"]
                .as_array_mut()
                .unwrap()
                .pop();
            no_continuation["local_order"]["w"] = json!([0]);
            no_continuation["lifecycle"]["prefix"]
                .as_array_mut()
                .unwrap()
                .pop();
            no_continuation["lifecycle"]["bindings"]
                .as_array_mut()
                .unwrap()
                .pop();
            no_continuation["lifecycle"]["horizon"] = json!({"observations":1,"checkpoint":2});
            assert_native_scope(
                &assess(system, budget, cancel, &no_continuation),
                route,
                false,
            );

            // An actually executed Seen event remains an independent fact. It must
            // not gain the structural Timeout exception merely because it is absent.
            let mut unobserved_match = checkpoint(system, true, true);
            unobserved_match["observations"]
                .as_array_mut()
                .unwrap()
                .remove(1);
            unobserved_match["local_order"]["w"] = json!([0, 1]);
            unobserved_match["lifecycle"]["bindings"] = json!([
                {"observation":0,"transition":0},{"observation":1,"transition":2}
            ]);
            unobserved_match["lifecycle"]["horizon"]["observations"] = json!(2);
            assert_native_scope(
                &assess(system, budget, cancel, &unobserved_match),
                route,
                false,
            );
        },
    );
}
