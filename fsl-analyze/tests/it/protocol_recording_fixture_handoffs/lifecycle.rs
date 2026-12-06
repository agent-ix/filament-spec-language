// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original source/package recording authority over independently authored Pay observations.

use super::{authored_checkpoint, with_fixture_routes, FinalCheckpoint};
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use fsl_analyze::protocol_analysis::recording::{
    recording_assessment_native, RecordingAssessment, RecordingNativeFacts,
};
use fsl_foundation::WorkflowInstanceKey;
use fsl_replay::ConformanceRecoveryOutcome;
use ix_trace_rs::trace;
use serde_json::Value;

fn diagnostic(native: &RecordingNativeFacts) -> String {
    format!(
        "evidence={:?}; original-prefix={:?}; owner={:?}; summary_available={}",
        native.evidence_refusal(),
        native.prefix_refusal(),
        native.owner_refusal(),
        native.instance_recovery().is_some()
    )
}

fn check_checkpoint(checkpoint: FinalCheckpoint, expected: ConformanceRecoveryOutcome) {
    with_fixture_routes(|route, _, system, budget, cancel, definition| {
        let recording = authored_checkpoint(system, budget, cancel, definition, checkpoint);
        let selected = WorkflowInstanceKey::try_new("test/workflow".into(), b"w-1".to_vec())
            .expect("authored opaque workflow key");
        let assessed = recording_assessment_native(
            system,
            &serde_json::to_vec(&recording).unwrap(),
            &fsl_semantics::model::observation::DocumentRef {
                authority: "test".into(),
                identity: "recording".into(),
            },
            &Default::default(),
            Some(&selected),
            None,
            budget,
            cancel,
            NativeJoinLocus {
                // with_fixture_routes authors exactly one original selected item.
                source: NativeJoinLocusSource::PreparationOutput(0),
                form: "recording-lifecycle-fixture",
            },
        )
        .unwrap_or_else(|error| panic!("{route}: {error}"));
        let native = assessed
            .native_facts()
            .expect("original retained domain facts");
        assert!(
            native.evidence_refusal().is_none(),
            "{route}: {}",
            diagnostic(native)
        );
        assert!(
            native.prefix_refusal().is_none(),
            "{route}: {}",
            diagnostic(native)
        );
        assert!(
            native.owner_refusal().is_none(),
            "{route}: {}",
            diagnostic(native)
        );
        let summaries = native
            .instance_recovery()
            .expect("bidirectional original coverage");
        assert_eq!(summaries.len(), 1, "{route}");
        assert_eq!(summaries[0].instance, selected, "{route}");
        assert_eq!(summaries[0].outcome, expected, "{route}");
        let compensation = assessed
            .obligations
            .iter()
            .find(|row| row.obligation.kind == "compensation")
            .expect("the authored Refund registration");
        if matches!(checkpoint, FinalCheckpoint::Activated) {
            assert_eq!(compensation.witness, [1], "{route}");
            assert_eq!(
                compensation.attempt_outcomes.as_deref(),
                Some([].as_slice())
            );
        } else {
            assert_eq!(compensation.witness, [1, 4, 5], "{route}");
            let attempts = compensation.attempt_outcomes.as_deref().unwrap();
            assert_eq!(attempts.len(), 1, "{route}");
            assert_eq!(attempts[0].observation, 4, "{route}");
            assert_eq!(attempts[0].outcome, "successful", "{route}");
        }
        assert_eq!(assessed.closure.state, "open", "{route}");
    });
}

#[test]
#[trace("FSpec-FR-737-AC-8", "FR-895-AC-54")]
fn genuine_source_and_package_recovered_record_determines_native_recovery() {
    check_checkpoint(
        FinalCheckpoint::Recovered,
        ConformanceRecoveryOutcome::Recovered,
    );
}

#[test]
#[trace("FSpec-FR-737-AC-8", "FR-895-AC-56")]
fn genuine_source_and_package_unsuccessful_recovery_preserves_successful_attempt() {
    check_checkpoint(
        FinalCheckpoint::Unrecovered,
        ConformanceRecoveryOutcome::Unrecovered,
    );
}

#[test]
#[trace("FSpec-FR-737-AC-8")]
fn genuine_source_and_package_active_thread_authorizes_pending_without_offered_completion() {
    check_checkpoint(
        FinalCheckpoint::Activated,
        ConformanceRecoveryOutcome::Pending,
    );
}

fn check_evidence_refusal(mutate: impl Fn(&mut Value), pointer: &str) {
    with_fixture_routes(|route, _, system, budget, cancel, definition| {
        let mut recording = authored_checkpoint(
            system,
            budget,
            cancel,
            definition,
            FinalCheckpoint::Recovered,
        );
        mutate(&mut recording);
        let selected =
            WorkflowInstanceKey::try_new("test/workflow".into(), b"w-1".to_vec()).unwrap();
        let assessed = recording_assessment_native(
            system,
            &serde_json::to_vec(&recording).unwrap(),
            &fsl_semantics::model::observation::DocumentRef {
                authority: "test".into(),
                identity: "recording".into(),
            },
            &Default::default(),
            Some(&selected),
            None,
            budget,
            cancel,
            NativeJoinLocus {
                source: NativeJoinLocusSource::PreparationOutput(0),
                form: "recording-lifecycle-fixture",
            },
        )
        .unwrap_or_else(|error| panic!("{route}: ordinary authored rows must admit: {error}"));
        let native = assessed
            .native_facts()
            .expect("original retained domain facts");
        let refusal = native
            .evidence_refusal()
            .unwrap_or_else(|| panic!("{route}: {}", diagnostic(native)));
        assert!(refusal.is_lifecycle_evidence(), "{route}");
        assert_eq!(refusal.pointer(), Some(pointer), "{route}");
        assert!(native.instance_recovery().is_none(), "{route}");
        assert_settled_raw_rows(&assessed);
    });
}

fn assert_settled_raw_rows(assessed: &RecordingAssessment) {
    let compensation = assessed
        .obligations
        .iter()
        .find(|row| row.obligation.kind == "compensation")
        .expect("original decided Refund obligation survives evidence refusal");
    assert_eq!(compensation.witness, [1, 4, 5]);
    let attempts = compensation.attempt_outcomes.as_deref().unwrap();
    assert_eq!(attempts.len(), 1);
    assert_eq!(attempts[0].observation, 4);
    assert_eq!(attempts[0].outcome, "successful");
    assert_eq!(assessed.closure.state, "open");
}

#[test]
#[trace("FSpec-FR-737-AC-8")]
fn genuine_source_and_package_wrong_horizon_retains_decided_rows_without_summary() {
    check_evidence_refusal(
        |recording| {
            recording["lifecycle"]["horizon"]["observations"] = 5.into();
        },
        "/lifecycle/horizon/observations",
    );
}

#[test]
#[trace("FSpec-FR-737-AC-8")]
fn genuine_source_and_package_wrong_post_key_retains_decided_rows_without_summary() {
    check_evidence_refusal(
        |recording| {
            // This is an authentic earlier full key, supplied at the wrong checkpoint.
            recording["lifecycle"]["prefix"][4]["post_state"] =
                recording["lifecycle"]["prefix"][3]["post_state"].clone();
        },
        "/lifecycle/prefix/4/post_state",
    );
}

#[test]
#[trace("FSpec-FR-737-AC-8")]
fn genuine_source_and_package_wrong_activation_trigger_retains_decided_rows_without_summary() {
    check_evidence_refusal(
        |recording| {
            // Paid is observed at step 1; the actual activation is caused by Fail at step 2.
            recording["observations"][3]["evidence"]["trigger"] = 1.into();
        },
        "/observations/3/evidence/trigger",
    );
}

#[test]
#[trace("FSpec-FR-737-AC-8")]
fn genuine_source_and_package_wrong_reference_identity_does_not_match_native_effect() {
    check_evidence_refusal(
        |recording| {
            recording["observations"][1]["record"]["reference"]["key"] =
                "not-the-admitted-cell".into();
        },
        "/observations/1/record",
    );
}

#[test]
#[trace("FSpec-FR-737-AC-8")]
fn genuine_source_and_package_recovery_record_refuses_unknown_declared_field() {
    check_evidence_refusal(
        |recording| {
            recording["observations"][5]["record"]["invented"] = true.into();
        },
        "/observations/5/record",
    );
}

#[test]
#[trace("FSpec-FR-737-AC-8")]
fn genuine_source_and_package_recovery_record_requires_its_declared_integer_field_type() {
    check_evidence_refusal(
        |recording| {
            recording["observations"][5]["record"]["bal"] = "0".into();
        },
        "/observations/5/record",
    );
}
