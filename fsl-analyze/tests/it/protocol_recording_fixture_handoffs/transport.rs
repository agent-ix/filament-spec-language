// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine finite channel copies and reverse recording coverage.

use super::*;
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use fsl_analyze::protocol_analysis::recording::{
    recording_assessment_native, RecordingAssessment, RecordingFact, RecordingVerdict,
};
use fsl_foundation::WorkflowInstanceKey;
use fsl_replay::ConformanceRecoveryOutcome;

pub(super) const FLOW: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t0 = "filament.temporal.infinite-trace/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/litmus";
record Ack { ok: Boolean; }
protocol Flow using pp over (k: M::Core) on origin {
role Buyer on M::Cell;
role Seller on M::Cell;
channel Order from Buyer to Seller carries Ack ordering unordered delivery at-least-once capacity 4 overflow block;
run sequence Main {
send Placed via Order as (placed: Ack) { placed.ok };
receive GotOne via Order of Main::Placed as (got1: Ack) { true };
receive GotTwo via Order of Main::Placed as (got2: Ack) { true };
}
finish Done as (d: Boolean) { d };
}
"#;

pub(super) fn checkpoint(system: &ProtocolSystem<'_, Sc>, unobserved_copy: bool) -> Value {
    let bounds = native_fixture_bounds(system);
    let mut ctx = fsl_replay_spine::route::route_ctx(&bounds, crate::route::storage());
    let (selector, mut state) = system
        .try_initial(&mut ctx)
        .expect("actual initial states")
        .into_iter()
        .enumerate()
        .next()
        .expect("actual initial selector");
    let mut prefix = Vec::new();
    let mut bindings = Vec::new();
    let (sent, next) = advance(system, &state, |step| step.kind() == StepKind::Send);
    bindings.push(json!({"observation":0,"transition":prefix.len()}));
    prefix.push(raw_step(system, &sent, &next));
    state = next;
    let original_entry = &sent.queue_flow().unwrap().entry;
    let (copy_a, next) = advance(system, &state, |step| {
        step.kind() == StepKind::Duplicate
            && step
                .queue_flow()
                .is_some_and(|flow| &flow.entry == original_entry)
    });
    prefix.push(raw_step(system, &copy_a, &next));
    state = next;
    let (copy_b, next) = advance(system, &state, |step| {
        step.kind() == StepKind::Duplicate
            && step
                .queue_flow()
                .is_some_and(|flow| &flow.entry == original_entry)
    });
    prefix.push(raw_step(system, &copy_b, &next));
    state = next;
    assert_ne!(
        copy_a.delivery(),
        copy_b.delivery(),
        "actual copied deliveries differ"
    );
    if unobserved_copy {
        let (extra, next) = advance(system, &state, |step| {
            step.kind() == StepKind::Duplicate
                && step
                    .queue_flow()
                    .is_some_and(|flow| &flow.entry == original_entry)
        });
        prefix.push(raw_step(system, &extra, &next));
        state = next;
    }
    for (position, delivery) in [(1usize, copy_a.delivery()), (2, copy_b.delivery())] {
        let (receive, next) = advance(system, &state, |step| {
            step.kind() == StepKind::Receive && step.delivery() == delivery
        });
        bindings.push(json!({"observation":position,"transition":prefix.len()}));
        prefix.push(raw_step(system, &receive, &next));
        state = next;
    }
    let (finish, next) = advance(system, &state, |step| {
        step.kind() == StepKind::Finish
            && matches!(step.binder_record(), Some(NativeValue::Boolean(true)))
    });
    bindings.push(json!({"observation":3,"transition":prefix.len()}));
    prefix.push(raw_step(system, &finish, &next));
    let mut send = authored_observation(
        "send",
        "Flow::Main::Placed",
        json!({"message":"m-1","delivery":"d-0"}),
    );
    send["role"] = json!("Buyer");
    send["record"] = json!({"ok":true});
    let mut receive_a = authored_observation(
        "receive",
        "Flow::Main::GotOne",
        json!({"message":"m-1","delivery":"d-1"}),
    );
    receive_a["role"] = json!("Seller");
    receive_a["record"] = json!({"ok":true});
    let mut receive_b = authored_observation(
        "receive",
        "Flow::Main::GotTwo",
        json!({"message":"m-1","delivery":"d-2"}),
    );
    receive_b["role"] = json!("Seller");
    receive_b["record"] = json!({"ok":true});
    let mut finished = authored_observation("finish", "Flow::Done", json!({}));
    finished["role"] = json!("Buyer");
    finished["record"] = json!(true);
    json!({"format":"filament.protocol-recording/1","protocol":"Flow",
        "execution_instance":{"authority":"test/workflow","kind":"workflow-instance","identity":EXECUTION_INSTANCE},
        "observations":[send,receive_a,receive_b,finished],
        "local_order":{"Buyer":[0,3],"Seller":[1,2]},
        "correlations":[{"send":0,"receive":1},{"send":0,"receive":2}],
        "closure":{"state":"closed","premises":[{"kind":"execution","node":"Flow::Done"}]},
        "lifecycle":{"initial_state":selector,"prefix":prefix,"bindings":bindings,
            "horizon":{"observations":4,"checkpoint":if unobserved_copy {7} else {6}}}})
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
            identity: "transport-recording".into(),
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
            form: "recording-transport-fixture",
        },
    )
    .unwrap_or_else(|error| panic!("ordinary original transport admission: {error}"))
}

fn assert_duplicate_row(assessment: &RecordingAssessment) {
    let row = assessment
        .obligations()
        .iter()
        .find(|row| row.obligation.kind == "channel-premise")
        .unwrap();
    // At-least-once has no maximum delivery count. The actual two copies are
    // retained as a duplicate fact, independently of that satisfied premise.
    assert_eq!(row.verdict, RecordingVerdict::Satisfied);
    assert_eq!(row.cause, None);
    assert!(row.witness.is_empty());
    let duplicate = assessment
        .facts()
        .iter()
        .find_map(|fact| match fact {
            RecordingFact::DuplicateDelivery {
                channel,
                message,
                delivery_keys,
                value,
            } => Some((channel, message, delivery_keys, value)),
            _ => None,
        })
        .expect("two distinct authored receives establish a duplicate delivery fact");
    assert_eq!(duplicate.0, "Order");
    assert_eq!(duplicate.1, &json!("m-1"));
    assert_eq!(duplicate.2.len(), 2);
    assert_eq!(duplicate.3, "duplicate");
}

#[test]
#[trace("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-11", "FR-895-AC-54")]
fn genuine_source_and_package_copied_deliveries_are_covered_by_distinct_receives() {
    with_fixture_routes_for(
        FLOW,
        "Flow",
        FixtureModel::Litmus,
        None,
        |route, _, system, budget, cancel, _| {
            let recording = checkpoint(system, false);
            let assessed = assess(system, budget, cancel, &recording);
            assert_duplicate_row(&assessed);
            let facts = assessed.native_facts().unwrap();
            assert!(
                facts.owner_refusal().is_none(),
                "{route}: {:?}",
                facts.owner_refusal()
            );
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
            assert_eq!(
                facts.instance_recovery().unwrap()[0].outcome,
                ConformanceRecoveryOutcome::Untriggered,
                "{route}"
            );
        },
    );
}

#[test]
#[trace("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-11")]
fn genuine_source_and_package_unobserved_transport_copy_keeps_raw_rows_incomplete() {
    with_fixture_routes_for(
        FLOW,
        "Flow",
        FixtureModel::Litmus,
        None,
        |route, _, system, budget, cancel, _| {
            let assessed = assess(system, budget, cancel, &checkpoint(system, true));
            assert_duplicate_row(&assessed);
            let facts = assessed.native_facts().unwrap();
            assert!(
                facts.owner_refusal().is_none(),
                "{route}: {:?}",
                facts.owner_refusal()
            );
            assert!(
                facts.evidence_refusal().is_none(),
                "{route}: {:?}",
                facts.evidence_refusal()
            );
            assert!(
                facts.instance_recovery().is_none(),
                "unobserved actual copy is not covered: {route}"
            );
        },
    );
}

#[test]
#[trace("FSpec-FR-737-AC-10", "FR-895-AC-54")]
fn genuine_source_and_package_wrong_copy_label_refuses_after_raw_admission() {
    with_fixture_routes_for(
        FLOW,
        "Flow",
        FixtureModel::Litmus,
        None,
        |route, _, system, budget, cancel, _| {
            let mut recording = checkpoint(system, false);
            recording["observations"][1]["keys"]["delivery"] = json!("d-0");
            let assessed = assess(system, budget, cancel, &recording);
            assert_duplicate_row(&assessed);
            let facts = assessed.native_facts().unwrap();
            assert!(
                facts.owner_refusal().is_none(),
                "{route}: {:?}",
                facts.owner_refusal()
            );
            assert_eq!(
                facts.evidence_refusal().and_then(|error| error.pointer()),
                Some("/observations/1/keys/delivery"),
                "{route}"
            );
            assert!(facts.instance_recovery().is_none());
        },
    );
}
