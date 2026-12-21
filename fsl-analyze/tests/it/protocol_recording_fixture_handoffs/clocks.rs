// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact external clock readings over the original source/package Await owner.

use super::{await_window, with_fixture_routes_and_subject_for, FixtureModel};
use fsl_analyze::protocol_analysis::recording::{
    recording_assessment_decision, RecordingCause, RecordingVerdict,
};
use fsl_foundation::WorkflowInstanceKey;
use ix_trace_rs::trace;
use serde_json::json;

#[test]
#[trace("FR-895-AC-52", "FSpec-FR-737-AC-2", "FR-990-AC-12")]
fn genuine_source_and_package_exact_clock_readings_preserve_window_witness_and_causality() {
    with_fixture_routes_and_subject_for(
        await_window::SOURCE,
        "P",
        FixtureModel::Fill,
        Some(("c", "s")),
        |route, _, system, _budget, cancel, _definitions, subject, original| {
            let original_protocol = original.checked().protocol("P").expect("authored protocol");
            let finish = &original
                .checked()
                .protocol_node_keys("P")
                .expect("actual checked key owner")
                .nodes()[&original_protocol
                .finish()
                .as_ref()
                .expect("declared Finish")
                .0];
            let selected = WorkflowInstanceKey::try_new(
                "test/workflow".to_owned(),
                super::EXECUTION_INSTANCE.to_vec(),
            )
            .unwrap();
            let baseline = await_window::checkpoint(system, true, false);
            let mut causal = [None, None];
            for (case, reading, closed, verdict, cause, witness) in [
                (
                    "inclusive lower",
                    Some(json!("0")),
                    false,
                    RecordingVerdict::Satisfied,
                    None,
                    vec![1],
                ),
                (
                    "inclusive upper",
                    Some(json!("1")),
                    false,
                    RecordingVerdict::Satisfied,
                    None,
                    vec![1],
                ),
                (
                    "legacy numeric upper",
                    Some(json!(1)),
                    false,
                    RecordingVerdict::Satisfied,
                    None,
                    vec![1],
                ),
                (
                    "late",
                    Some(json!("2")),
                    false,
                    RecordingVerdict::Violated,
                    Some(RecordingCause::Unexpected),
                    vec![1],
                ),
                (
                    "exact fraction",
                    Some(json!("1/2")),
                    false,
                    RecordingVerdict::Satisfied,
                    None,
                    vec![1],
                ),
                (
                    "signed outside",
                    Some(json!("-1/2")),
                    false,
                    RecordingVerdict::Violated,
                    Some(RecordingCause::Unexpected),
                    vec![1],
                ),
                (
                    "unread open",
                    None,
                    false,
                    RecordingVerdict::Pending,
                    None,
                    vec![],
                ),
                (
                    "unread closed",
                    None,
                    true,
                    RecordingVerdict::Violated,
                    Some(RecordingCause::Missing),
                    vec![],
                ),
                (
                    "read closed",
                    Some(json!("1")),
                    true,
                    RecordingVerdict::Satisfied,
                    None,
                    vec![1],
                ),
            ] {
                let mut recording = baseline.clone();
                let observation = recording["observations"][1]
                    .as_object_mut()
                    .expect("authored Seen event");
                match reading {
                    Some(reading) => {
                        observation.insert("clocks".to_owned(), json!({"c":reading}));
                    }
                    None => {
                        observation.remove("clocks");
                    }
                }
                recording["closure"] = if closed {
                    json!({"state":"closed","premises":[{"kind":"execution","node":"P::Done"}]})
                } else {
                    json!({"state":"open","premises":[]})
                };
                let (assessment, _, _) = recording_assessment_decision(
                    &subject.model.simulation.input,
                    "P",
                    &serde_json::to_vec(&recording).unwrap(),
                    fsl_analyze::protocol_analysis::recording::RecordingDecisionSelection {
                        population: None,
                        capacities: &subject.capacities,
                        compensation_limits: &Default::default(),
                        execution_instance: Some(&selected),
                        workflow_bindings: None,
                    },
                    finish,
                    &mut crate::route::TestRoot::with_cancel(cancel).exec(),
                )
                .unwrap_or_else(|error| panic!("{route}/{case}: {error}"));
                let rows = assessment
                    .obligations()
                    .iter()
                    .filter(|row| {
                        row.obligation.kind == "window"
                            && row.obligation.node.as_deref() == Some("P::Main::W1")
                    })
                    .collect::<Vec<_>>();
                assert_eq!(rows.len(), 1, "{route}/{case}");
                assert_eq!(rows[0].verdict, verdict, "{route}/{case}");
                assert_eq!(rows[0].cause, cause, "{route}/{case}");
                assert_eq!(rows[0].witness, witness, "{route}/{case}");
                let actual_causal = assessment
                    .obligations()
                    .iter()
                    .filter(|row| row.obligation.kind == "causal-order")
                    .map(|row| {
                        (
                            row.obligation.clone(),
                            row.verdict,
                            row.cause,
                            row.witness.clone(),
                        )
                    })
                    .collect::<Vec<_>>();
                let causal = &mut causal[usize::from(closed)];
                if let Some(expected) = causal.as_ref() {
                    assert_eq!(
                        &actual_causal, expected,
                        "{route}/{case}: clock values supply no causal edge"
                    );
                } else {
                    *causal = Some(actual_causal);
                }
                assert_eq!(
                    recording["lifecycle"], baseline["lifecycle"],
                    "{route}: clock annotations never rewrite actual prefix wrappers"
                );
            }
        },
    );
}

#[test]
#[trace("FSpec-FR-737-AC-14", "FR-895-AC-52", "FR-895-AC-62")]
fn genuine_source_and_package_replayed_compensation_attempt_has_one_window() {
    super::with_fixture_routes(|route, _, system, budget, cancel, definition| {
        let mut recording = super::authored_retry_checkpoint(system, budget, cancel, definition);
        let prefix = recording["lifecycle"]["prefix"].clone();
        let alias = recording["observations"][5].clone();
        recording["observations"]
            .as_array_mut()
            .unwrap()
            .insert(6, alias);
        let bindings = recording["lifecycle"]["bindings"].as_array_mut().unwrap();
        let mut alias_binding = bindings
            .iter()
            .find(|binding| binding["observation"] == 5)
            .unwrap()
            .clone();
        alias_binding["observation"] = json!(6);
        for binding in bindings.iter_mut() {
            let position = binding["observation"].as_u64().unwrap();
            if position >= 6 {
                binding["observation"] = json!(position + 1);
            }
        }
        bindings.push(alias_binding);
        recording["lifecycle"]["horizon"]["observations"] = json!(8);
        recording["local_order"] = json!({"w": [0,1,2,3,4,5,6,7]});
        let selected = WorkflowInstanceKey::try_new(
            "test/workflow".into(),
            super::EXECUTION_INSTANCE.to_vec(),
        )
        .unwrap();
        let assessment = fsl_analyze::protocol_analysis::recording::recording_assessment_native(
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
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::PreparationOutput(0),
                form: "recording-clock-replay-fixture",
            },
        )
        .unwrap_or_else(|error| panic!("{route}: {error}"));
        let windows = assessment
            .obligations()
            .iter()
            .filter(|row| row.obligation.kind == "window")
            .map(|row| (row.verdict, row.cause, row.witness.clone()))
            .collect::<Vec<_>>();
        assert_eq!(
            windows,
            vec![
                (RecordingVerdict::Satisfied, None, vec![4]),
                (RecordingVerdict::Satisfied, None, vec![5]),
            ],
            "{route}"
        );
        let compensation = assessment
            .obligations()
            .iter()
            .find(|row| row.obligation.kind == "compensation")
            .unwrap();
        assert_eq!(compensation.witness, [1, 4, 5, 7], "{route}");
        assert_eq!(
            compensation
                .attempt_outcomes
                .as_ref()
                .unwrap()
                .iter()
                .map(|attempt| attempt.observation)
                .collect::<Vec<_>>(),
            [4, 5],
            "{route}"
        );
        let facts = assessment.native_facts().unwrap();
        assert!(
            facts.evidence_refusal().is_none(),
            "{route}: {:?}",
            facts.evidence_refusal()
        );
        assert!(
            facts.prefix_refusal().is_none(),
            "{route}: {:?}",
            facts.prefix_refusal()
        );
        assert!(
            facts.owner_refusal().is_none(),
            "{route}: {:?}",
            facts.owner_refusal()
        );
        assert_eq!(
            facts
                .instance_recovery()
                .expect("same genuine native prefix")[0]
                .outcome,
            fsl_replay::ConformanceRecoveryOutcome::Recovered,
            "{route}"
        );
        assert_eq!(recording["lifecycle"]["prefix"], prefix, "{route}");
    });
}
