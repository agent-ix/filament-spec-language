// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixed native issuance ignores publication labels and owns the one-shot cut check.

use super::*;
use filament_contract_model::{
    NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{ProtocolSystem, Sc};
use fsl_replay_base::outcome::recording_vocabulary::{
    ConformanceClosureOutput, ConformanceGlobalOutput, RecordingConformanceOutput,
};
use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal;
use fsl_replay_engine::protocol_analysis::recording::{
    assess_recording_native, NativeRecordingRequest, NativeRecordingSystem, RecordingRefusal,
};
use fsl_replay_engine::protocol_analysis::recording_input::Input;
use std::cell::Cell;
use std::sync::Mutex;

#[derive(Clone, Copy, Debug)]
enum Publication {
    Skips,
    Repeats,
    Contradicts,
    RefusesBefore,
    DeniesThenIgnores,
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
        both_routes_with(
            RECORDING_PROTOCOL,
            |route, _package, mut subject, object| {
                let cancel = Cancel::new();
                let original = (
                    Arc::new(Mutex::new(NativeJoinBudget::new(
                        1_000_000_000,
                        1_000_000_000,
                    ))),
                    filament_semantic_value::identity_limits::IdentityLimits {
                        input_bytes: 8_000_000,
                    },
                );
                subject.model.simulation.input = subject
                    .model
                    .simulation
                    .input
                    .clone()
                    .with_reference_budget(Arc::clone(&original.0), original.1);
                let model = ModelSystem::new(subject.model.simulation.clone())
                    .expect("original checked model");
                model.cancel_plan_with(&cancel);
                let system = match subject.model.simulation.input.protocol_definition("Flow") {
                    Some(fsl_eval::simulation::model::ProtocolDefinition::Source(_)) => {
                        ProtocolSystem::new(model, &subject, Sc)
                    }
                    Some(fsl_eval::simulation::model::ProtocolDefinition::Package(_)) => {
                        ProtocolSystem::new_package(model, &subject, Sc)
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
                    &cancel,
                    locus,
                    &root,
                    incremental,
                    "protocol-analysis",
                    fsl_replay_engine::protocol_analysis::recording::published_accounting(),
                )
                .unwrap_or_else(|error| panic!("{route}/{mode:?} native preflight: {error}"));
                let calls = Cell::new(0);
                let checked = Cell::new(0);
                let result = assess_recording_native(request, |assessment, _, _, check| {
                    calls.set(calls.get() + 1);
                    let output = raw(matches!(mode, Publication::Contradicts));
                    if calls.get() != 1 {
                        return Ok(output);
                    }
                    assert_eq!(
                        assessment.global().label,
                        "refuted",
                        "the real send before its prerequisite receive: {route}"
                    );
                    match mode {
                        Publication::Skips | Publication::Contradicts => Ok(output),
                        Publication::Repeats => {
                            let before = original.0.lock().unwrap().consumed();
                            assert!(check(), "the actual cut reproduces: {route}");
                            checked.set(checked.get() + 1);
                            let once = original.0.lock().unwrap().consumed();
                            assert!(
                                once.work > before.work,
                                "the original ledger funds real cut work"
                            );
                            assert!(check(), "the same original successful check is reused");
                            assert_eq!(
                                original.0.lock().unwrap().consumed(),
                                once,
                                "no repeated work or refund"
                            );
                            Ok(output)
                        }
                        Publication::RefusesBefore => Err(RecordingRefusal::new(
                            "invalid-value",
                            "earlier publication refusal",
                            None,
                        )),
                        Publication::DeniesThenIgnores => {
                            let mut budget = original.0.lock().unwrap();
                            let remaining = budget.work_limit() - budget.consumed().work;
                            budget
                                .accounted_charge(
                                    NativeJoinChargeKind::Work,
                                    u128::from(remaining),
                                    locus,
                                )
                                .unwrap();
                            drop(budget);
                            assert!(!check(), "the original unpaid gate request refuses");
                            let first = original.0.lock().unwrap().first_unpaid();
                            assert!(first.is_some());
                            assert!(!check(), "the same first refusal is reused");
                            assert_eq!(original.0.lock().unwrap().first_unpaid(), first);
                            Err(RecordingRefusal::new(
                                "invalid-value",
                                "later ignored gate refusal",
                                None,
                            )
                            .with_safe_output(output))
                        }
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
                if matches!(mode, Publication::DeniesThenIgnores) {
                    assert!(!completion.has_checked_refutation());
                    let refusal = completion
                        .assessment()
                        .native_facts()
                        .unwrap()
                        .owner_refusal()
                        .unwrap();
                    let Some(NativeProtocolPrefixRefusal::Budget {
                        denied,
                        consumed,
                        limits,
                        locus: actual_locus,
                    }) = refusal.native_prefix()
                    else {
                        panic!("the gate's original typed budget refusal survives the later hook error: {refusal}")
                    };
                    let budget = original.0.lock().unwrap();
                    assert_eq!(Some(*denied), budget.first_unpaid());
                    assert_eq!(*consumed, budget.consumed());
                    assert_eq!(limits.work, budget.work_limit());
                    assert_eq!(limits.storage, budget.storage_limit());
                    assert_eq!(*actual_locus, budget.first_unpaid_locus());
                    assert_eq!(*actual_locus, Some(locus));
                    assert_eq!(
                        calls.get(),
                        1,
                        "no prefix publication after the first gate refusal"
                    );
                    drop(budget);
                    let (terminal, _) = settle_recording_native(completion, None);
                    assert!(terminal.is_none(), "gate denial cannot issue a refutation");
                } else {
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
                    let cut: serde_json::Value =
                        serde_json::from_slice(checked_cut.bytes()).unwrap();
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
                }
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
fn native_recording_issuer_retains_the_original_first_publication_or_gate_refusal() {
    for mode in [Publication::RefusesBefore, Publication::DeniesThenIgnores] {
        check_publication(mode);
    }
}

#[test]
#[trace("FR-289-AC-3", "FR-895-AC-56", "FR-895-AC-58")]
fn native_stream_capture_preserves_first_denial_and_the_previously_admitted_state() {
    use fsl_replay_engine::protocol_analysis::recording::{
        ProtocolSession, SessionOpen, SessionRecord,
    };
    use std::sync::atomic::{AtomicBool, Ordering};
    both_routes(|route, _package, subject, _object| {
        if route != "package" {
            return;
        } // The stream's public route accepts admitted packages only.
        let original = Arc::new(Mutex::new(NativeJoinBudget::new(
            1_000_000_000,
            1_000_000_000,
        )));
        let input = subject
            .model
            .simulation
            .input
            .clone()
            .with_reference_budget(
                Arc::clone(&original),
                filament_semantic_value::identity_limits::IdentityLimits {
                    input_bytes: 8_000_000,
                },
            );
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(0),
            form: "recording_native_assessment",
        };
        let armed = Arc::new(AtomicBool::new(false));
        let consumed_at_capture = Arc::new(Mutex::new(None));
        let cancel = Cancel::observing({
            let armed = Arc::clone(&armed);
            let original = Arc::clone(&original);
            let consumed_at_capture = Arc::clone(&consumed_at_capture);
            move || {
                if armed.swap(false, Ordering::AcqRel) {
                    let mut budget = original.lock().unwrap();
                    let remaining = budget.work_limit() - budget.consumed().work;
                    budget
                        .accounted_charge(NativeJoinChargeKind::Work, u128::from(remaining), locus)
                        .unwrap();
                    *consumed_at_capture.lock().unwrap() = Some(budget.consumed());
                }
            }
        });
        let instance = fsl_foundation::WorkflowInstanceKey::try_new(
            "native-stream-contract".into(),
            vec![0, 255, 128],
        )
        .unwrap();
        let mut session = ProtocolSession::open_native(
            &input,
            SessionOpen {
                protocol: "Flow",
                execution_instance: Some(instance.clone()),
                workflow_bindings: None,
                compensation_limits: Default::default(),
                accounting: fsl_replay_engine::protocol_analysis::recording::published_accounting(),
                retained_positions: 4,
                observation_input_bytes: 1_048_576,
            },
            &cancel,
        )
        .unwrap();
        let opened = session.take_native_completion().unwrap();
        let (opened_terminal, _) = settle_recording_native(opened, None);
        assert!(opened_terminal.is_some());
        let observation = |message: &str, delivery: &str| {
            serde_json::json!({
                "kind":"send", "node":"Flow::Main::Sent", "role":"Left", "instance":instance,
                "keys":{"message":message,"delivery":delivery},"record":{"ok":true},
            })
        };
        session
            .step(SessionRecord::Observation {
                observation: observation("m1", "d1"),
                correlates: None,
            })
            .unwrap();
        let admitted = session
            .take_native_completion()
            .expect("funded genuine admitted capture");
        let (mut terminal, _) = settle_recording_native(admitted, None);
        assert!(!matches!(
            terminal.as_ref().unwrap().value(),
            TerminalValue::Refuted
        ));
        let native = terminal.as_mut().unwrap();
        let observation_owner = (Arc::clone(&original), input.reference_budget().unwrap().1);
        let prepared = fsl_replay_base::proof_result::RecordingObservationStorage::prepare(
            &observation_owner,
            &cancel,
            native.backend().map(BackendId::as_str),
            NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(0),
                form: "recording_result_observation",
            },
        )
        .unwrap();
        let observed: fsl_replay_base::proof_result::TerminalRecord = native
            .clone_recording_observation(prepared)
            .expect("the original owner funds an observation without cloning native standing");
        assert!(
            std::ptr::eq(native.value(), observed.value()),
            "the original value owner stays shared"
        );
        assert_eq!(native.backend(), observed.backend());
        assert_eq!(
            std::mem::size_of::<TerminalRecord>(),
            std::mem::size_of::<fsl_replay_base::proof_result::TerminalRecord>(),
            "authority erasure does not alter the already-funded record footprint"
        );
        let before = serde_json::to_value(session.assessment()).unwrap();
        // Raw package reading precedes native capture and uses its existing
        // refusal family. Exhaust the same ledger at capture's first native poll.
        armed.store(true, Ordering::Release);
        let refusal = session
            .step(SessionRecord::Observation {
                observation: observation("m2", "d2"),
                correlates: None,
            })
            .expect_err(
                "the new native capture refuses before it can commit the violating observation",
            );
        let Some(NativeProtocolPrefixRefusal::Budget {
            denied,
            consumed,
            limits,
            locus: actual_locus,
        }) = refusal.native_prefix()
        else {
            panic!("the actual original capture denial is typed: {refusal}")
        };
        assert_eq!(denied.kind, NativeJoinChargeKind::Work);
        assert_eq!(
            denied.amount, 1,
            "the first unpaid request is native ownership capture"
        );
        assert_eq!(
            *consumed,
            consumed_at_capture
                .lock()
                .unwrap()
                .expect("capture polled the original handle")
        );
        assert_eq!(*actual_locus, Some(locus));
        let budget = original.lock().unwrap();
        assert_eq!(Some(*denied), budget.first_unpaid());
        assert_eq!(*consumed, budget.consumed());
        assert_eq!(limits.work, budget.work_limit());
        assert_eq!(limits.storage, budget.storage_limit());
        drop(budget);
        assert_eq!(serde_json::to_value(session.assessment()).unwrap(), before);
        assert!(
            session.take_native_completion().is_none(),
            "no new standing for the unadmitted row"
        );
        cancel.cancel(CancelCause::Requested);
        assert!(
            matches!(
                refusal.native_prefix(),
                Some(NativeProtocolPrefixRefusal::Budget { .. })
            ),
            "a later cancellation cannot replace the captured original budget denial"
        );
        assert!(!matches!(terminal.unwrap().value(), TerminalValue::Refuted));
    });
}
