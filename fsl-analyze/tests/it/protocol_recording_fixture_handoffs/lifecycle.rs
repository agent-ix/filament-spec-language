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
            fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
                compensation_limits: &Default::default(),
                execution_instance: Some(&selected),
                workflow_bindings: None,
            },
            budget,
            &mut crate::route::TestRoot::with_cancel(cancel).exec(),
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
            .obligations()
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
        assert_eq!(assessed.closure().state, "open", "{route}");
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
            fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
                compensation_limits: &Default::default(),
                execution_instance: Some(&selected),
                workflow_bindings: None,
            },
            budget,
            &mut crate::route::TestRoot::with_cancel(cancel).exec(),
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
        .obligations()
        .iter()
        .find(|row| row.obligation.kind == "compensation")
        .expect("original decided Refund obligation survives evidence refusal");
    assert_eq!(compensation.witness, [1, 4, 5]);
    let attempts = compensation.attempt_outcomes.as_deref().unwrap();
    assert_eq!(attempts.len(), 1);
    assert_eq!(attempts[0].observation, 4);
    assert_eq!(attempts[0].outcome, "successful");
    assert_eq!(assessed.closure().state, "open");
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

#[test]
#[trace("FSpec-FR-737-AC-8", "FR-895-AC-54")]
fn genuine_source_and_package_retry_joins_the_actual_first_attempt() {
    with_fixture_routes(|route, _, system, budget, cancel, definition| {
        let recording = super::authored_retry_checkpoint(system, budget, cancel, definition);
        let selected = WorkflowInstanceKey::try_new("test/workflow".into(), b"w-1".to_vec())
            .expect("authored opaque workflow key");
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
                form: "recording-retry-fixture",
            },
        )
        .unwrap_or_else(|error| panic!("{route}: {error}"));
        let facts = assessed.native_facts().expect("actual original admission");
        assert!(
            facts.evidence_refusal().is_none(),
            "{route}: {}",
            diagnostic(facts)
        );
        assert!(
            facts.prefix_refusal().is_none(),
            "{route}: {}",
            diagnostic(facts)
        );
        assert!(
            facts.owner_refusal().is_none(),
            "{route}: {}",
            diagnostic(facts)
        );
        let rows = facts
            .instance_recovery()
            .unwrap_or_else(|| panic!("{route}: {}", diagnostic(facts)));
        assert_eq!(rows.len(), 1, "{route}");
        assert_eq!(rows[0].instance, selected, "{route}");
        assert_eq!(
            rows[0].outcome,
            ConformanceRecoveryOutcome::Recovered,
            "{route}"
        );
        let compensation = assessed
            .obligations()
            .iter()
            .find(|row| row.obligation.kind == "compensation")
            .unwrap();
        assert_eq!(compensation.witness, [1, 4, 5, 6], "{route}");
        let attempts = compensation.attempt_outcomes.as_deref().unwrap();
        assert_eq!(attempts.len(), 2, "{route}");
        assert_eq!(attempts[0].observation, 4, "{route}");
        assert_eq!(attempts[0].outcome, "failed", "{route}");
        assert_eq!(attempts[1].observation, 5, "{route}");
        assert_eq!(attempts[1].outcome, "successful", "{route}");
    });
}

#[test]
#[trace("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-11")]
fn genuine_source_and_package_incremental_retains_original_full_horizon() {
    with_fixture_routes(|route, _, system, budget, cancel, definition| {
        let recording = super::authored_retry_checkpoint(system, budget, cancel, definition);
        let selected =
            WorkflowInstanceKey::try_new("test/workflow".into(), b"w-1".to_vec()).unwrap();
        let (settled, prefixes) =
            fsl_analyze::protocol_analysis::recording::recording_assessment_native_prefixes(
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
                    form: "recording-incremental-fixture",
                },
            )
            .unwrap_or_else(|error| panic!("{route}: {error}"));
        let facts = settled
            .native_facts()
            .expect("actual settled original owner");
        assert!(
            facts.owner_refusal().is_none(),
            "{route}: {}",
            diagnostic(facts)
        );
        assert!(
            facts.evidence_refusal().is_none(),
            "{route}: {}",
            diagnostic(facts)
        );
        let summary = facts
            .instance_recovery()
            .unwrap_or_else(|| panic!("{route}: {}", diagnostic(facts)));
        assert_eq!(summary.len(), 1, "{route}");
        assert_eq!(
            summary[0].outcome,
            ConformanceRecoveryOutcome::Recovered,
            "{route}"
        );
        let prefixes = prefixes.expect("all requested prefix owners actually prepared");
        assert_eq!(prefixes.len(), 7, "seven actual original observations");
        assert!(
            std::sync::Arc::ptr_eq(prefixes.last().unwrap(), &settled),
            "full prefix shares the actual settled owner"
        );
        for prefix in &prefixes[..6] {
            let partial = prefix.native_facts().expect("actual partial admission");
            assert!(
                partial.instance_recovery().is_none(),
                "partial history has no full N/L authority"
            );
            assert!(
                partial.owner_refusal().is_none(),
                "{route}: {}",
                diagnostic(partial)
            );
        }
        let compensation = settled
            .obligations()
            .iter()
            .find(|row| row.obligation.kind == "compensation")
            .unwrap();
        assert_eq!(
            compensation.witness,
            [1, 4, 5, 6],
            "original witness association survives prefix preparation"
        );
    });
}

use super::{
    authored_mixed_checkpoint, with_fixture_routes_for, FixtureModel, MixedCheckpoint, PAY_THREE,
    PAY_TWO,
};

fn assess_declared_checkpoint(
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, fsl_eval::simulation::protocol::Sc>,
    budget: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    recording: &Value,
) -> Result<
    std::sync::Arc<RecordingAssessment>,
    fsl_analyze::protocol_analysis::recording::RecordingRefusal,
> {
    let selected = WorkflowInstanceKey::try_new("test/workflow".into(), b"w-1".to_vec()).unwrap();
    recording_assessment_native(
        system,
        &serde_json::to_vec(recording).unwrap(),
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
            form: "recording-definition-fixture",
        },
    )
}

#[test]
#[trace("FSpec-FR-737-AC-13", "FSpec-FR-737-AC-14", "FR-895-AC-62")]
fn genuine_source_and_package_shared_labels_keep_each_definition_and_native_mixed_status() {
    for (source, mode, pending) in [
        (PAY_TWO, MixedCheckpoint::PartiallyRecovered, false),
        (PAY_THREE, MixedCheckpoint::PendingPrecedence, true),
    ] {
        with_fixture_routes_for(
            source,
            "Pay",
            FixtureModel::Fill,
            Some(("c", "s")),
            |route, _, system, budget, cancel, definitions| {
                let recording =
                    authored_mixed_checkpoint(system, budget, cancel, definitions, mode);
                let assessed = assess_declared_checkpoint(system, budget, cancel, &recording)
                    .unwrap_or_else(|error| panic!("{route}: {error}"));
                let facts = assessed.native_facts().unwrap();
                assert!(
                    facts.evidence_refusal().is_none(),
                    "{route}: {}",
                    diagnostic(facts)
                );
                assert!(
                    facts.owner_refusal().is_none(),
                    "{route}: {}",
                    diagnostic(facts)
                );
                let summary = facts
                    .instance_recovery()
                    .unwrap_or_else(|| panic!("{route}: {}", diagnostic(facts)));
                assert_eq!(summary.len(), 1);
                assert_eq!(
                    summary[0].outcome,
                    if pending {
                        ConformanceRecoveryOutcome::Pending
                    } else {
                        ConformanceRecoveryOutcome::PartiallyRecovered
                    }
                );
                let rows = assessed
                    .obligations()
                    .iter()
                    .filter(|row| row.obligation.kind == "compensation")
                    .collect::<Vec<_>>();
                assert_eq!(
                    rows.len(),
                    if pending { 3 } else { 2 },
                    "same effect and shared labels produce one row per actual definition"
                );
                let (red, blue) = if pending { (8, 9) } else { (7, 8) };
                for (row, attempt, recovery) in [(rows[0], red, 1), (rows[1], blue, 4)] {
                    assert_eq!(
                        row.verdict,
                        fsl_analyze::protocol_analysis::recording::RecordingVerdict::Satisfied
                    );
                    assert!(row.cause.is_none());
                    assert_eq!(row.witness, [0, recovery, attempt]);
                    let outcomes = row.attempt_outcomes.as_deref().unwrap();
                    assert_eq!(outcomes.len(), 1);
                    assert_eq!(outcomes[0].observation, attempt);
                    assert_eq!(outcomes[0].outcome, "failed");
                }
                if pending {
                    assert_eq!(
                        rows[2].verdict,
                        fsl_analyze::protocol_analysis::recording::RecordingVerdict::Violated
                    );
                    assert_eq!(
                        rows[2].cause,
                        Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Missing)
                    );
                    assert_eq!(rows[2].witness, [0]);
                    assert_eq!(rows[2].attempt_outcomes.as_deref(), Some([].as_slice()));
                }
            },
        );
    }
}

#[test]
#[trace("FSpec-FR-737-AC-13", "FR-895-AC-63")]
fn genuine_source_and_package_foreign_definition_and_shape_errors_refuse_before_rows() {
    with_fixture_routes(|route, _, system, budget, cancel, definition| {
        let original = authored_checkpoint(
            system,
            budget,
            cancel,
            definition,
            FinalCheckpoint::Recovered,
        );
        let declared = original["observations"][3]["evidence"]["definition"].clone();
        for observation in [3, 4, 5] {
            for (field, value, suffix, cause, source_error) in [
                (
                    "package",
                    serde_json::json!("foreign-protocol"),
                    "",
                    "invalid-value",
                    None,
                ),
                (
                    "package",
                    serde_json::json!(false),
                    "/package",
                    "invalid-value",
                    Some(fsl_foundation::node_wire::NodeWireError::Package),
                ),
                (
                    "path",
                    serde_json::json!(false),
                    "",
                    "invalid-value",
                    Some(fsl_foundation::node_wire::NodeWireError::Shape),
                ),
                (
                    "path",
                    serde_json::json!([false]),
                    "/path",
                    "invalid-value",
                    Some(fsl_foundation::node_wire::NodeWireError::Path),
                ),
                (
                    "ordinal",
                    serde_json::json!(-1),
                    "/ordinal",
                    "invalid-value",
                    Some(fsl_foundation::node_wire::NodeWireError::Ordinal),
                ),
            ] {
                let mut recording = original.clone();
                if observation == 4 {
                    recording["observations"][observation]["evidence"] =
                        serde_json::json!({"definition":declared});
                }
                recording["observations"][observation]["evidence"]["definition"][field] = value;
                let error = assess_declared_checkpoint(system, budget, cancel, &recording)
                    .expect_err("ordinary declaration admission returns no assessment/rows");
                assert!(!error.is_lifecycle_evidence(), "{route}: {error}");
                assert_eq!(error.cause(), cause);
                assert_eq!(
                    error.pointer(),
                    Some(
                        format!("/observations/{observation}/evidence/definition{suffix}").as_str()
                    )
                );
                if let Some(expected) = source_error {
                    assert!(
                        matches!(
                            error.native_prefix(),
                            Some(fsl_replay::NativeProtocolPrefixRefusal::NodeWire(actual)) if actual == &expected
                        ),
                        "the pointer follows the original reader's typed category"
                    );
                }
            }
        }
        let mut missing = original.clone();
        missing["observations"][3]
            .as_object_mut()
            .unwrap()
            .remove("evidence");
        let error = assess_declared_checkpoint(system, budget, cancel, &missing).unwrap_err();
        assert!(!error.is_lifecycle_evidence());
        assert_eq!(error.cause(), "missing-member");
        assert_eq!(error.pointer(), Some("/observations/3/evidence"));
        let mut missing = original.clone();
        missing["observations"][4]["evidence"] = serde_json::json!({});
        let error = assess_declared_checkpoint(system, budget, cancel, &missing).unwrap_err();
        assert!(!error.is_lifecycle_evidence());
        assert_eq!(error.cause(), "missing-member");
        assert_eq!(error.pointer(), Some("/observations/4/evidence/definition"));
        let mut extra = original.clone();
        extra["observations"][4]["evidence"] =
            serde_json::json!({"definition":declared,"x~/":true});
        let error = assess_declared_checkpoint(system, budget, cancel, &extra).unwrap_err();
        assert!(!error.is_lifecycle_evidence());
        assert_eq!(error.cause(), "invalid-value");
        assert_eq!(error.pointer(), Some("/observations/4/evidence/x~0~1"));
    });
}

#[test]
#[trace("FSpec-FR-737-AC-13", "FSpec-FR-737-AC-14", "FR-895-AC-62")]
fn genuine_source_and_package_ambiguous_attempt_requires_definition_and_qualified_replay_once() {
    with_fixture_routes_for(
        PAY_TWO,
        "Pay",
        FixtureModel::Fill,
        Some(("c", "s")),
        |route, _, system, budget, cancel, definitions| {
            let original = authored_mixed_checkpoint(
                system,
                budget,
                cancel,
                definitions,
                MixedCheckpoint::PartiallyRecovered,
            );
            let mut missing = original.clone();
            missing["observations"][7]
                .as_object_mut()
                .unwrap()
                .remove("evidence");
            let error = assess_declared_checkpoint(system, budget, cancel, &missing).expect_err(
                "different labels or native binding cannot resolve absent raw definition",
            );
            assert!(!error.is_lifecycle_evidence(), "{route}");
            assert_eq!(error.cause(), "missing-member");
            assert_eq!(error.pointer(), Some("/observations/7/evidence"));
            // Replay is inserted adjacent in real local order and binds the SAME physical action.
            let mut replay = original.clone();
            let count = replay["observations"].as_array().unwrap().len();
            let copy = replay["observations"][7].clone();
            replay["observations"].as_array_mut().unwrap().push(copy);
            let order = replay["local_order"]["w"].as_array_mut().unwrap();
            let at = order.iter().position(|value| value == 7).unwrap() + 1;
            order.insert(at, serde_json::json!(count));
            let physical = replay["lifecycle"]["bindings"]
                .as_array()
                .unwrap()
                .iter()
                .find(|binding| binding["observation"] == 7)
                .unwrap()["transition"]
                .clone();
            replay["lifecycle"]["bindings"]
                .as_array_mut()
                .unwrap()
                .push(serde_json::json!({"observation":count,"transition":physical}));
            replay["lifecycle"]["horizon"]["observations"] = serde_json::json!(count + 1);
            let assessed = assess_declared_checkpoint(system, budget, cancel, &replay)
                .unwrap_or_else(|error| panic!("{route}: {error}"));
            let facts = assessed.native_facts().unwrap();
            assert!(
                facts.instance_recovery().is_some(),
                "{route}: {}",
                diagnostic(facts)
            );
            let rows = assessed
                .obligations()
                .iter()
                .filter(|row| row.obligation.kind == "compensation")
                .collect::<Vec<_>>();
            assert_eq!(rows.len(), 2);
            assert_eq!(rows[0].witness, [0, 1, 7]);
            assert_eq!(rows[0].attempt_outcomes.as_deref().unwrap().len(), 1);
            let mut conflicting = replay;
            conflicting["observations"][count]["outcome"] = serde_json::json!("successful");
            let error = assess_declared_checkpoint(system, budget, cancel, &conflicting)
                .expect_err("same qualified key unequal outcome refuses before rows");
            assert!(!error.is_lifecycle_evidence());
            assert_eq!(
                error.pointer(),
                Some(format!("/observations/{count}/outcome").as_str())
            );
        },
    );
}

#[test]
#[trace("FSpec-FR-737-AC-13", "FR-895-AC-63")]
fn genuine_source_and_package_valid_raw_definition_wrong_native_template_retains_actual_rows() {
    with_fixture_routes_for(
        PAY_TWO,
        "Pay",
        FixtureModel::Fill,
        Some(("c", "s")),
        |route, _, system, budget, cancel, definitions| {
            let mut recording = authored_mixed_checkpoint(
                system,
                budget,
                cancel,
                definitions,
                MixedCheckpoint::PartiallyRecovered,
            );
            // Both definitions apply to Paid. Raw B is legitimate, but its bound action is genuine A.
            let blue = recording["observations"][8]["evidence"]["definition"].clone();
            recording["observations"][7]["evidence"]["definition"] = blue;
            recording["observations"][7]["keys"]["compensation_attempt"] =
                serde_json::json!("a-A-wrong-template");
            let assessed = assess_declared_checkpoint(system, budget, cancel, &recording)
                .unwrap_or_else(|error| panic!("{route}: raw definition must admit: {error}"));
            let facts = assessed.native_facts().unwrap();
            let error = facts
                .evidence_refusal()
                .unwrap_or_else(|| panic!("{route}: {}", diagnostic(facts)));
            assert!(error.is_lifecycle_evidence());
            assert_eq!(error.pointer(), Some("/lifecycle/bindings/5/transition"));
            assert!(facts.instance_recovery().is_none());
            let rows = assessed
                .obligations()
                .iter()
                .filter(|row| row.obligation.kind == "compensation")
                .collect::<Vec<_>>();
            assert_eq!(rows.len(), 2);
            assert_eq!(rows[0].witness, [0, 1]);
            assert!(rows[0].attempt_outcomes.as_deref().unwrap().is_empty());
            assert_eq!(rows[1].witness, [0, 4, 7, 8]);
            let attempts = rows[1].attempt_outcomes.as_deref().unwrap();
            assert_eq!(attempts.len(), 2);
            assert_eq!(attempts[0].observation, 7);
            assert_eq!(attempts[1].observation, 8);
        },
    );
}

#[test]
#[trace("FSpec-FR-737-AC-13", "FR-895-AC-63")]
fn genuine_source_and_package_unique_applicable_definition_omission_and_wrong_effect() {
    with_fixture_routes_for(
        super::PAY_OTHER_EFFECT,
        "Pay",
        FixtureModel::Fill,
        Some(("c", "s")),
        |route, _, system, budget, cancel, definitions| {
            assert_eq!(
                definitions.len(),
                2,
                "the original protocol declares TWO definitions for different effects"
            );
            let original = authored_checkpoint(
                system,
                budget,
                cancel,
                definitions.get(&0).unwrap(),
                FinalCheckpoint::Recovered,
            );
            assert!(original["observations"][4].get("evidence").is_none());
            let legacy = assess_declared_checkpoint(system, budget, cancel, &original)
                .unwrap_or_else(|error| {
                    panic!("{route}: sole applicable declaration proves omission: {error}")
                });
            assert!(legacy.native_facts().unwrap().instance_recovery().is_some());
            let mut explicit = original.clone();
            explicit["observations"][4]["evidence"] = serde_json::json!({"definition":original["observations"][3]["evidence"]["definition"]});
            let explicit = assess_declared_checkpoint(system, budget, cancel, &explicit).unwrap();
            assert_eq!(
                legacy.obligations(),
                explicit.obligations(),
                "admitted omission and actual explicit definition have identical raw results"
            );
            let root = crate::route::TestRoot::with_cancel(cancel);
            let exec = root.exec();
            let foreign_effect = fsl_foundation::node_wire::node_key_to_json(
                definitions.get(&1).unwrap(),
                exec.bounds(),
                exec.builder(),
            )
            .expect("the original checked key writer");
            for observation in [3, 4, 5] {
                let mut wrong = original.clone();
                if observation == 4 {
                    wrong["observations"][observation]["evidence"] =
                        serde_json::json!({"definition":foreign_effect});
                } else {
                    wrong["observations"][observation]["evidence"]["definition"] =
                        foreign_effect.clone();
                }
                let error = assess_declared_checkpoint(system, budget, cancel, &wrong)
                    .expect_err("same protocol but wrong actual effect refuses before rows");
                assert!(!error.is_lifecycle_evidence());
                assert_eq!(error.cause(), "invalid-value");
                assert_eq!(
                    error.pointer(),
                    Some(format!("/observations/{observation}/evidence/definition").as_str())
                );
            }
        },
    );
}
#[test]
#[trace("FR-895-AC-58", "FR-895-AC-61", "FSpec-FR-737-AC-10")]
fn genuine_source_and_package_incremental_preserves_permuted_original_indices() {
    with_fixture_routes(|route, _, system, budget, cancel, definition| {
        let mut recording = super::authored_retry_checkpoint(system, budget, cancel, definition);
        // Forward, effect, event, activation, failed, retry, recovery remain in
        // actual causal order; only their authored array positions change.
        let old_to_original = [4usize, 1, 6, 2, 5, 0, 3];
        let observations = recording["observations"].as_array_mut().unwrap();
        let old = std::mem::take(observations);
        let mut placed = vec![serde_json::Value::Null; old.len()];
        for (position, mut observation) in old.into_iter().enumerate() {
            if observation["kind"] == "activate" {
                observation["evidence"]["trigger"] = serde_json::json!(old_to_original[2]);
            }
            placed[old_to_original[position]] = observation;
        }
        *observations = placed;
        recording["local_order"]["w"] = serde_json::json!(old_to_original);
        for binding in recording["lifecycle"]["bindings"].as_array_mut().unwrap() {
            let old = usize::try_from(binding["observation"].as_u64().unwrap()).unwrap();
            binding["observation"] = serde_json::json!(old_to_original[old]);
        }
        let selected =
            WorkflowInstanceKey::try_new("test/workflow".into(), b"w-1".to_vec()).unwrap();
        let (settled, prefixes) =
            fsl_analyze::protocol_analysis::recording::recording_assessment_native_prefixes(
                system,
                &serde_json::to_vec(&recording).unwrap(),
                &fsl_semantics::model::observation::DocumentRef {
                    authority: "test".into(),
                    identity: "permuted-recording".into(),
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
                    form: "recording-permuted-incremental-fixture",
                },
            )
            .unwrap_or_else(|error| panic!("{route}: {error}"));
        let facts = settled.native_facts().unwrap();
        assert!(
            facts.owner_refusal().is_none(),
            "{route}: {}",
            diagnostic(facts)
        );
        assert!(
            facts.evidence_refusal().is_none(),
            "{route}: {}",
            diagnostic(facts)
        );
        assert_eq!(
            facts.instance_recovery().unwrap()[0].outcome,
            ConformanceRecoveryOutcome::Recovered
        );
        let prefixes = prefixes.expect("all requested original prefix owners prepared");
        assert_eq!(prefixes.len(), 7, "{route}");
        assert!(std::sync::Arc::ptr_eq(&prefixes[6], &settled));
        fn compensation(
            assessment: &fsl_analyze::protocol_analysis::recording::RecordingAssessment,
        ) -> &fsl_analyze::protocol_analysis::recording::RecordingObligation {
            assessment
                .obligations()
                .iter()
                .find(|row| row.obligation.kind == "compensation")
                .unwrap()
        }
        let failed = compensation(&prefixes[4]);
        assert_eq!(
            failed.witness,
            [1, 5],
            "original positions, not compact [0,3]: {route}"
        );
        assert_eq!(
            failed.attempt_outcomes.as_ref().unwrap()[0].observation,
            5,
            "{route}"
        );
        let retry = compensation(&prefixes[5]);
        assert_eq!(
            retry.witness,
            [1, 0, 5],
            "effect first, then ORIGINAL array order: {route}"
        );
        let attempts = retry.attempt_outcomes.as_ref().unwrap();
        assert_eq!(
            (attempts[0].observation, attempts[0].outcome.as_str()),
            (0, "successful")
        );
        assert_eq!(
            (attempts[1].observation, attempts[1].outcome.as_str()),
            (5, "failed")
        );
        assert_eq!(compensation(&settled).witness, [1, 0, 3, 5], "{route}");
        for prefix in &prefixes[..6] {
            assert!(prefix.native_facts().unwrap().instance_recovery().is_none());
        }
    });
}

#[test]
#[trace(
    "FSpec-FR-737-AC-14",
    "FSpec-FR-737-AC-11",
    "FR-895-AC-62",
    "FR-991-AC-4"
)]
fn genuine_source_and_package_equal_effect_replay_preserves_closed_scope_and_native_coverage() {
    with_fixture_routes(|route, _, system, budget, cancel, definition| {
        let mut recording = authored_checkpoint(
            system,
            budget,
            cancel,
            definition,
            FinalCheckpoint::Recovered,
        );
        recording["closure"] = serde_json::json!({"state":"closed","premises":[
            {"kind":"execution","node":"Pay::Done"},
            {"kind":"workflow","node":"Pay::Main::Paid"}]});
        let baseline = assess_declared_checkpoint(system, budget, cancel, &recording).expect(route);
        let original_prefix = recording["lifecycle"]["prefix"].clone();
        let equal_effect = recording["observations"][1].clone();
        recording["observations"]
            .as_array_mut()
            .unwrap()
            .insert(2, equal_effect);
        recording["observations"][4]["evidence"]["trigger"] = serde_json::json!(3);
        recording["local_order"]["w"] = serde_json::json!([0, 1, 2, 3, 4, 5, 6]);
        let bindings = recording["lifecycle"]["bindings"].as_array_mut().unwrap();
        for binding in bindings.iter_mut() {
            let position = binding["observation"].as_u64().unwrap();
            if position >= 2 {
                binding["observation"] = serde_json::json!(position + 1);
            }
        }
        bindings.insert(2, serde_json::json!({"observation":2,"transition":1}));
        recording["lifecycle"]["horizon"]["observations"] = serde_json::json!(7);
        assert_eq!(
            recording["lifecycle"]["prefix"], original_prefix,
            "one actual physical BEO is replayed"
        );
        let replayed = assess_declared_checkpoint(system, budget, cancel, &recording).expect(route);
        for assessment in [&baseline, &replayed] {
            assert!(
                assessment
                    .obligations()
                    .iter()
                    .filter(|row| row.obligation.kind == "enabledness")
                    .all(|row| row.verdict
                        == fsl_analyze::protocol_analysis::recording::RecordingVerdict::Satisfied),
                "{route}: metadata and equal replay are not extra forward executions"
            );
            let closure = assessment
                .obligations()
                .iter()
                .find(|row| row.obligation.kind == "closure")
                .unwrap();
            assert_eq!(
                closure.verdict,
                fsl_analyze::protocol_analysis::recording::RecordingVerdict::Violated,
                "{route}: one complete workflow scope still lacks observed Finish"
            );
            assert_eq!(
                closure.cause,
                Some(fsl_analyze::protocol_analysis::recording::RecordingCause::Missing)
            );
            assert!(closure.witness.is_empty());
            let native = assessment.native_facts().unwrap();
            assert!(
                native.evidence_refusal().is_none(),
                "{route}: {}",
                diagnostic(native)
            );
            assert!(
                native.owner_refusal().is_none(),
                "{route}: {}",
                diagnostic(native)
            );
            assert_eq!(
                native
                    .instance_recovery()
                    .unwrap_or_else(|| panic!("{route}: {}", diagnostic(native)))[0]
                    .outcome,
                ConformanceRecoveryOutcome::Recovered
            );
        }
        let compensation = replayed
            .obligations()
            .iter()
            .find(|row| row.obligation.kind == "compensation")
            .unwrap();
        assert_eq!(
            compensation.witness,
            [1, 5, 6],
            "equal replay adds no logical registration or witness member: {route}"
        );
    });
}

#[test]
#[trace("FR-895-AC-1", "FR-990-AC-12")]
fn genuine_source_and_package_repeat_uses_original_maximum_for_distinct_forward_actions() {
    use super::{with_fixture_routes_and_subject_for, FixtureModel};
    use fsl_analyze::protocol_analysis::recording::{
        recording_assessment_decision, RecordingCause, RecordingVerdict,
    };
    use serde_json::json;
    const REPEATED: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/fill";
protocol Count using pp over (k: M::Cell) on origin {
role w on M::Cell;
run sequence Main {
repeat Loop by w visible () max 2 while { true } sequence Body {
event Work by w as (r: Boolean) { r };
} exhausted sequence Out { }
}
finish Done as (d: Boolean) { d };
}
"#;
    with_fixture_routes_and_subject_for(
        REPEATED,
        "Count",
        FixtureModel::Fill,
        None,
        |route, _, _, _, cancel, _, subject, original| {
            let protocol = original
                .checked()
                .protocol("Count")
                .expect("authored protocol");
            let finish = &original
                .checked()
                .protocol_node_keys("Count")
                .expect("original checked identities")
                .nodes()[&protocol.finish().as_ref().unwrap().0];
            let execution =
                WorkflowInstanceKey::try_new("test/repeat".to_owned(), b"separate-origin".to_vec())
                    .unwrap();
            for count in [2usize, 3] {
                let recording = json!({
                    "format":"filament.protocol-recording/1", "protocol":"Count",
                    "execution_instance":execution,
                    "observations":(0..count).map(|_| json!({
                        "kind":"event", "node":"Count::Main::Loop::Body::Work",
                        "role":"w", "record":true, "keys":{}
                    })).collect::<Vec<_>>(),
                    "local_order":{"w":(0..count).collect::<Vec<_>>()},
                    "correlations":[], "closure":{"state":"open","premises":[]}
                });
                let (assessment, _, _) = recording_assessment_decision(
                    &subject.model.simulation.input,
                    "Count",
                    &serde_json::to_vec(&recording).unwrap(),
                    fsl_analyze::protocol_analysis::recording::RecordingDecisionSelection {
                        population: None,
                        capacities: &subject.capacities,
                        compensation_limits: &Default::default(),
                        execution_instance: Some(&execution),
                        workflow_bindings: None,
                    },
                    finish,
                    &mut crate::route::TestRoot::with_cancel(cancel).exec(),
                )
                .unwrap_or_else(|error| panic!("{route}, count={count}: {error}"));
                assert!(
                    !assessment.obligations().iter().any(|row| {
                        row.obligation.kind == "constraint"
                            && row.obligation.node.as_deref() == Some("Count::Main::Loop")
                    }),
                    "{route}: a Repeat guard is not an observation-required constraint"
                );
                let row = assessment
                    .obligations()
                    .iter()
                    .find(|row| {
                        row.obligation.kind == "control"
                            && row.obligation.node.as_deref() == Some("Count::Main::Loop")
                    })
                    .expect("actual Repeat obligation");
                assert_eq!(
                    row.verdict,
                    if count == 2 {
                        RecordingVerdict::Satisfied
                    } else {
                        RecordingVerdict::Violated
                    },
                    "{route}, count={count}"
                );
                assert_eq!(
                    row.cause,
                    (count == 3).then_some(RecordingCause::Duplicated)
                );
                assert_eq!(row.witness, (0..count).collect::<Vec<_>>(), "{route}");
                let unexpected = assessment.obligations().iter().any(|row| {
                    row.obligation.kind == "enabledness"
                        && row.cause == Some(RecordingCause::Unexpected)
                });
                assert_eq!(unexpected, count == 3, "{route}, count={count}");
            }
        },
    );
}
