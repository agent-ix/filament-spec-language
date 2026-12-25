// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixed native issuance ignores publication labels and owns the one-shot cut check.

use super::*;
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{ProtocolSystem, Sc};
use fsl_replay_base::outcome::recording_vocabulary::{
    ConformanceClosureOutput, ConformanceGlobalOutput, RecordingConformanceOutput,
};
use fsl_replay_engine::protocol_analysis::recording::{
    assess_recording_native, NativeRecordingRequest, NativeRecordingSystem, RecordingRefusal,
};
use fsl_replay_engine::protocol_analysis::recording_input::Input;
use std::cell::Cell;

#[derive(Clone, Copy, Debug)]
enum Publication {
    Skips,
    Repeats,
    Contradicts,
    RefusesBefore,
}

const RECORDING_PROTOCOL: &str = r#"
record Ack { ok: Boolean; }
protocol Flow using pp over (k: M::Counter) on origin {
    role Left on M::Counter;
    role Right on M::Counter;
    channel Wire from Left to Right carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;
    channel Reply from Right to Left carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;
    run sequence Main {
        send Sent via Wire as (msg: Ack) { true };
        receive Received via Wire of Sent as (received: Ack) { true };
        send Later via Reply as (later: Ack) { true };
    }
    finish Done as (zz: Boolean) { true };
}
"#;

fn raw(contradictory: bool) -> Arc<RecordingConformanceOutput> {
    Arc::new(RecordingConformanceOutput {
        obligations: Vec::new(),
        closure: ConformanceClosureOutput {
            state: "open".into(),
            premises: Vec::new(),
            producer: "recording".into(),
        },
        global: contradictory.then(|| ConformanceGlobalOutput {
            label: "proved".into(),
            basis: "exhaustive".into(),
            complete: true,
            cause: None,
        }),
        instance_recovery: None,
        max_messages: None,
        projections: None,
        recording: None,
        replay: None,
        prefixes: None,
    })
}

fn check_publication(mode: Publication) {
    for incremental in [false, true] {
        let preparation = fsl_replay_base::test_support::FixtureContext::new();
        let preparation_eval = fsl_eval::context::EvalContext::route_root(
            preparation.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let original = (
            Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
                preparation_eval.bounds(),
                preparation_eval.builder(),
            )),
            filament_semantic_value::identity_limits::IdentityLimits {
                input_bytes: 8_000_000,
            },
        );
        both_routes_budgeted(
            RECORDING_PROTOCOL,
            Some(&original),
            |route, _package, mut subject, object| {
                // FR-895-AC-56: native recording runs only under the cancel
                // handle of the operation's original budget.
                let fixture = fsl_replay_base::test_support::FixtureContext::new()
                    .with_cancel(preparation.bounds().cancel().clone());
                let mut eval = fsl_eval::context::EvalContext::route_root(
                    fixture.bounds(),
                    filament_eval::StorageLimits::default(),
                    fsl_eval::context::StorageSettings {
                        builder: "storage.builder_bytes",
                        pending: "storage.session_bytes",
                    },
                );
                subject.model.simulation.input = subject
                    .model
                    .simulation
                    .input
                    .clone()
                    .with_reference_budget(Arc::clone(&original.0), original.1);
                let model = ModelSystem::new(subject.model.simulation.clone(), &mut eval)
                    .expect("original checked model");
                let system = match subject.model.simulation.input.protocol_definition("Flow") {
                    Some(fsl_eval::simulation::model::ProtocolDefinition::Source(_)) => {
                        ProtocolSystem::new(model, &subject, Sc, &mut eval)
                    }
                    Some(fsl_eval::simulation::model::ProtocolDefinition::Package(_)) => {
                        ProtocolSystem::new_package(model, &subject, Sc, &mut eval)
                    }
                    None => panic!("the genuine {route} fixture retains its selected protocol"),
                }
                .unwrap_or_else(|error| panic!("original {route} checked protocol: {error}"))
                .with_identity_limits(original.1);
                let input = match system.model().input().reference_source_owner() {
                    Some(source) => Input::Source(source),
                    None => Input::PackageBorrowed(system.model().input()),
                };
                let selected_instance = fsl_foundation::WorkflowInstanceKey::try_new(
                    "native-recording-contract".into(),
                    vec![0, 255, 128],
                )
                .unwrap();
                let recording = serde_json::json!({
                "format":"filament.protocol-recording/1", "protocol":"Flow", "execution_instance":selected_instance,
                "observations":[
                    {"kind":"send", "node":"Flow::Main::Sent", "role":"Left", "instance":selected_instance,
                     "keys":{"message":"m1","delivery":"d1"},"record":{"ok":true}},
                    {"kind":"send", "node":"Flow::Main::Later", "role":"Right", "instance":selected_instance,
                     "keys":{"message":"m2","delivery":"d2"},"record":{"ok":true}}
                ],
                "local_order":{"Left":[0],"Right":[1]}, "correlations":[], "closure":{"state":"open","premises":[]}
            }).to_string();
                let limits = fsl_replay_engine::protocol_analysis::recording_request::RecordingCompensationLimits::default();
                let root = root(object);
                let locus = NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(17),
                    form: "recording_native_assessment",
                };
                let request = NativeRecordingRequest::bind(
                    RequestIndex::new(17),
                    &input,
                    "Flow",
                    NativeRecordingSystem::Sc(&system),
                    recording.as_bytes(),
                    None,
                    &subject.capacities,
                    &limits,
                    Some(&selected_instance),
                    None,
                    &original,
                    &eval,
                    locus,
                    &root,
                    incremental,
                    "protocol-analysis",
                )
                .unwrap_or_else(|error| panic!("{route}/{mode:?} native preflight: {error}"));
                let calls = Cell::new(0);
                let checked = Cell::new(0);
                let result =
                    assess_recording_native(request, &mut eval, |assessment, _, _, ctx, check| {
                        calls.set(calls.get() + 1);
                        let output = raw(matches!(mode, Publication::Contradicts));
                        if calls.get() != 1 {
                            return Ok(Ok(output));
                        }
                        assert_eq!(
                            assessment.global().label,
                            "refuted",
                            "the real send before its prerequisite receive: {route}"
                        );
                        match mode {
                            Publication::Skips | Publication::Contradicts => Ok(Ok(output)),
                            Publication::Repeats => {
                                let storage = original.0.storage();
                                let before = storage.live();
                                assert!(check(ctx), "the actual cut reproduces: {route}");
                                checked.set(checked.get() + 1);
                                let once = storage.live();
                                let cut = assessment.checked_counterexample().unwrap();
                                assert!(once > before, "the original storage retains the cut");
                                assert!(check(ctx), "the same original successful check is reused");
                                assert!(std::ptr::eq(
                                    cut,
                                    assessment.checked_counterexample().unwrap(),
                                ));
                                assert_eq!(
                                    storage.live(),
                                    once,
                                    "no extra storage is retained by a repeated check"
                                );
                                Ok(Ok(output))
                            }
                            Publication::RefusesBefore => Ok(Err(RecordingRefusal::new(
                                "invalid-value",
                                "earlier publication refusal",
                                None,
                            ))),
                        }
                    });
                if matches!(mode, Publication::RefusesBefore) {
                    let Err(refusal) = result else {
                        panic!("an earlier raw publication refusal cannot complete")
                    };
                    assert!(refusal.to_string().contains("earlier publication refusal"));
                    assert!(refusal.native_prefix().is_none());
                    assert_eq!(calls.get(), 1);
                    return;
                }
                let completion = result.unwrap_or_else(|error| panic!("{route}/{mode:?}: {error}"));
                assert_eq!(
                    completion.assessment().global().label,
                    "refuted",
                    "a wire label cannot replace the native decision"
                );
                assert!(
                    completion.has_checked_refutation(),
                    "skipping publication cannot skip its native check"
                );
                let checked_cut = completion.assessment().checked_counterexample().unwrap();
                assert_eq!(
                    checked_cut.owner().0,
                    vec![0, 1],
                    "the actual kept-original association"
                );
                assert_eq!(
                    checked_cut.owner().1,
                    Some(1),
                    "the actual compact deciding position"
                );
                let cut: serde_json::Value = serde_json::from_slice(checked_cut.bytes()).unwrap();
                assert_eq!(cut["observations"][1]["node"], "Flow::Main::Later");
                assert_eq!(cut["local_order"]["Left"], serde_json::json!([0]));
                assert_eq!(cut["local_order"]["Right"], serde_json::json!([1]));
                assert_eq!(
                    checked.get(),
                    usize::from(matches!(mode, Publication::Repeats))
                );
                assert_eq!(
                    calls.get(),
                    if incremental { 2 } else { 1 },
                    "one full check with the original prefix hook count"
                );
            },
        );
    }
}

#[test]
#[trace("FR-289-AC-3", "FR-895-AC-61", "FR-991-AC-4")]
fn native_recording_issuer_cannot_skip_or_repeat_the_original_cut_check() {
    for mode in [
        Publication::Skips,
        Publication::Repeats,
        Publication::Contradicts,
    ] {
        check_publication(mode);
    }
}

#[test]
#[trace("FR-289-AC-3", "FR-895-AC-56", "FR-991-AC-4")]
fn native_recording_issuer_retains_the_original_first_publication_refusal() {
    check_publication(Publication::RefusesBefore);
}
