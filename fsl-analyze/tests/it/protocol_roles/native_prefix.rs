// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-subject bounded prefixes; no imported native state or counterexample.

use super::*;
use filament_contract_model::{
    NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::CancelCause;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_engine_protocol::protocol_analysis::with_producer_native_protocol_prefix;
use fsl_eval::simulation::model::ReferenceBudget;
use fsl_replay::protocol_analysis::{
    admit_native_protocol_charge, admit_native_protocol_json_ownership,
    admit_recording_read_charge, native_protocol_recording_root_matches,
};
use fsl_replay::{
    NativeProtocolPrefixMember, NativeProtocolPrefixRefusal, SeparatingWitnessRecordWire,
};
use std::sync::{Arc, Mutex};

const WORK: u64 = 1_000_000_000;
const STORAGE: u64 = 1_000_000_000;
fn budget(work: u64, storage: u64) -> ReferenceBudget {
    (
        Arc::new(Mutex::new(NativeJoinBudget::new(work, storage))),
        IdentityLimits {
            input_bytes: 8_000_000,
        },
    )
}
fn world() -> World {
    World::new(
        &unit(
            ORIGIN,
            "",
            "",
            &format!("sequence Main {{ {} }}", touch("Work")),
        ),
        &["c"],
        &[0, 1],
    )
}
fn original<'a>(
    world: &'a World,
    budget: Option<&ReferenceBudget>,
    cancel: Option<&Cancel>,
) -> ProtocolSystem<'a, Sc> {
    let mut subject = world.subject();
    if let Some((budget, identity)) = budget {
        subject.model.simulation.input = subject
            .model
            .simulation
            .input
            .clone()
            .with_reference_budget(Arc::clone(budget), *identity);
    }
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("real fixture model");
    if let Some(cancel) = cancel {
        model.cancel_plan_with(cancel);
    }
    let mut system = ProtocolSystem::new(model, &subject, Sc).expect("real fixture protocol");
    if let Some((_, identity)) = budget {
        system = system.with_identity_limits(*identity);
    }
    system
}
fn raw_step(
    system: &ProtocolSystem<'_, Sc>,
    initial: usize,
) -> (Json, fsl_eval::simulation::StateKey) {
    let state = system
        .initial_iter()
        .nth(initial)
        .expect("selected genuine root")
        .expect("root admitted");
    let expansion = system.successors(&state).expect("native expansion");
    let (transition, next) = expansion
        .successors
        .into_iter()
        .next()
        .expect("one enabled native step");
    let key = system
        .encoded_state_key(&next, system.identity_limits())
        .expect("legacy concrete post-key");
    let mut raw = serde_json::json!({
        "transition": fsl_replay::shared_wire::protocol_transition_wire(&transition).expect("original transition writer"),
        "post_state": fsl_replay::shared_wire::StateLocus::from(&key),
    });
    if let Some(summary) = transition.finished_recovery_summary() {
        raw["recovery_summary"] = serde_json::json!(summary);
    }
    if let Some(send) = transition.send_record() {
        raw["send_record"] =
            fsl_replay::shared_wire::protocol_send_record_wire(send).expect("original send writer");
    }
    (raw, key)
}
fn read(raw: &Json) -> fsl_replay::ProtocolWireStep {
    fsl_replay::read_protocol_step(raw, "/steps/0").expect("shared raw-step reader")
}

#[trace("FR-895-AC-56", "FR-286-AC-41")]
#[test]
fn native_prefix_native_step_wire_bytes_are_pinned() {
    let world = world();
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let (raw, _) = raw_step(&system, 0);
    let step = read(&raw);
    let bytes =
        with_producer_native_protocol_prefix(&system, &allowance, 0, &[step], &cancel, |prefix| {
            let transition = prefix.transition(0).expect("matched native transition");
            let wire = fsl_replay::shared_wire::protocol_transition_wire(transition)
                .expect("the native transition has its existing wire spelling");
            filament_canonical::to_vec(&wire, filament_canonical::Limits::new(8_000_000))
                .expect("the native transition wire has canonical bytes")
        })
        .expect("the original native prefix matches its own transition");
    assert_eq!(
        bytes,
        br#"{"arguments":[],"node":"Main/Work","operation":"{\"node\":\"ix://test/fill/Cell/touch\",\"package\":\"test/fill\"}","receiver":{"identity":"63","object_type":{"original":{"node":"ix://test/fill/Cell","package":"test/fill"},"owner_effective_type":null},"type":"reference","universe":{"ordinal":0,"package":"test/fill","path":["model","object_type","ix://test/fill/Cell"]}},"step":"attempt","thread":{"instance":"0","steps":[],"type":"thread-path"},"type":"protocol-transition"}"#,
        "the native protocol transition bytes are unchanged"
    );
}

#[trace("FR-895-AC-54", "FR-895-AC-56", "FR-895-AC-59")]
#[test]
fn native_prefix_uses_original_numeric_initial_and_full_post_key() {
    let world = world();
    let original_budget = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&original_budget), Some(&cancel));
    for selected in 0..2 {
        with_producer_native_protocol_prefix(
            &system,
            &original_budget,
            selected,
            &[],
            &cancel,
            |prefix| {
                assert!(prefix.is_empty());
                assert_eq!(
                    crate::fill::v(prefix.checkpoint(0).expect("genuine root").model(), "c"),
                    selected as i64
                );
            },
        )
        .expect("numeric original root");
    }
    let (raw, key) = raw_step(&system, 0);
    with_producer_native_protocol_prefix(
        &system,
        &original_budget,
        0,
        &[read(&raw)],
        &cancel,
        |prefix| {
            assert_eq!(prefix.len(), 1);
            assert_eq!(prefix.state_key(1), Some(&key));
            assert!(prefix.transition(0).is_some());
            assert_eq!(
                crate::fill::v(prefix.checkpoint(0).expect("initial").model(), "c"),
                0
            );
        },
    )
    .expect("all three genuine native members match");
    assert!(matches!(
        with_producer_native_protocol_prefix(&system, &original_budget, 2, &[], &cancel, |_| ()),
        Err(NativeProtocolPrefixRefusal::Initial { index: 2 })
    ));
}

#[trace("FR-217-AC-12")]
#[test]
fn finish_counterexample_replays_native_summary() {
    let run = format!("sequence Main {{ {} }}", touch("Work"));
    let claim = "temporal Live using t0 over (k: M::Cell) clock \"model-steps\" \
                 on origin { always eventually holds(k.v = 2) }\n";
    let world = World::new(&(unit(ORIGIN, "", "", &run) + claim), &["c"], &[0]);
    let letters = CellV { holds: |v| v == 2 };
    let outcome = world.check(world.claim(&letters), None, None);
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("touch never sets the cell to two: {outcome:?}");
    };
    let subject = world.subject();
    let clause = &world.package.checked().temporal_clauses()[0];
    let item = OccurrenceKey::new(clause.identity().clone(), clause.claim().clone());
    let over = fsl_eval::simulation::protocol::over_reference(
        subject.model.simulation.clone(),
        "R",
        &subject.over,
    )
    .expect("the checked cell");
    let written = fsl_replay::protocol_temporal_wire(
        &counterexample,
        &fsl_replay::outcome::ProtocolWire {
            protocol: "R".to_owned(),
            over,
            roles: subject
                .roles
                .iter()
                .map(|role| (role.role.clone(), role.model.clone()))
                .collect(),
            capacities: Vec::new(),
            max_live_instances: None,
        },
        Some(&item),
    )
    .expect("the actual counterexample writer");
    let finish = &written["prefix"][1];
    assert_eq!(finish["transition"]["step"], "finish", "{written}");
    assert_eq!(finish["recovery_summary"], "untriggered");
    assert!(finish["transition"].get("recovery_summary").is_none());
    let trace_subject = ProtocolTraceSubject {
        model: ModelTraceSubject {
            timed: None,
            initial: world.initial.clone(),
            universes: universe(&world.extra.keys),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            stutter_closure: false,
        },
        protocol: subject.protocol,
        over: subject.over,
        roles: subject.roles,
        capacities: Vec::new(),
        memory: subject.memory,
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: None,
    };
    let limits = fsl_replay::CallerLimits::default();
    let source = fsl_replay::CheckedItemSource {
        package: &world.package,
        packages: &world.documents.packages,
        snapshots: &world.documents.snapshots,
        limits: &limits,
    };
    let replay = |document: &Json| {
        let wire = fsl_replay::read_protocol_counterexample(document).expect("valid shape");
        fsl_replay::replay_protocol_wire(&source, &trace_subject, &wire, &item)
    };
    assert!(matches!(
        replay(&written)
            .expect("the terminal lasso replays")
            .settlement(),
        fsl_replay::ModelTraceObservation::Reproduced { .. }
    ));
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let native = |document: &Json| {
        let steps = document["prefix"]
            .as_array()
            .unwrap()
            .iter()
            .map(read)
            .collect::<Vec<_>>();
        [
            with_producer_native_protocol_prefix(&system, &allowance, 0, &steps, &cancel, |_| ()),
            fsl_replay::with_native_protocol_prefix(
                &system,
                &allowance,
                0,
                &steps,
                &cancel,
                |_| (),
            ),
        ]
    };
    for result in native(&written) {
        result.expect("the emitted finish matches the native successor");
    }
    let mut stale = written.clone();
    stale["prefix"][1]["recovery_summary"] = Json::from("recovered");
    for result in native(&stale) {
        assert!(
            matches!(
                result,
                Err(NativeProtocolPrefixRefusal::Mismatch {
                    step: 1,
                    member: NativeProtocolPrefixMember::RecoverySummary
                })
            ),
            "{result:?}"
        );
    }
    assert!(matches!(
        replay(&stale), Err(ReplayRefusal::ModelTrace(refusal))
            if *refusal == fsl_replay::ModelTraceRefusal::NativeWire {
                pointer: "/prefix/1/recovery_summary".to_owned()
            }
    ));
    let mut nested = written;
    nested["prefix"][1]["transition"]["recovery_summary"] = Json::from("untriggered");
    assert!(matches!(fsl_replay::read_protocol_counterexample(&nested),
        Err(fsl_replay::TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "unknown-member", pointer
        }) if pointer == "/prefix/1/transition/recovery_summary"
    ));
}

#[trace("FR-895-AC-54", "FR-895-AC-56")]
#[test]
fn native_prefix_refuses_transition_send_presence_and_full_post_state_mismatch() {
    let world = world();
    let original_budget = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&original_budget), Some(&cancel));
    let (raw, _) = raw_step(&system, 0);
    let mut wrong_transition = raw.clone();
    wrong_transition["transition"] =
        serde_json::json!({"type":"protocol-transition", "step":"unreachable-step"});
    let mut wrong_record = raw.clone();
    wrong_record["send_record"] = Json::Null;
    let mut wrong_post = raw.clone();
    let other = system
        .initial_iter()
        .nth(1)
        .expect("second root")
        .expect("real root");
    let key = system
        .encoded_state_key(&other, system.identity_limits())
        .expect("different genuine root key");
    wrong_post["post_state"] =
        serde_json::to_value(fsl_replay::shared_wire::StateLocus::from(&key))
            .expect("shared key writer");
    for (raw, member) in [
        (wrong_transition, NativeProtocolPrefixMember::Transition),
        (wrong_record, NativeProtocolPrefixMember::SendRecord),
        (wrong_post, NativeProtocolPrefixMember::PostState),
    ] {
        assert!(
            matches!(with_producer_native_protocol_prefix(&system, &original_budget, 0, &[read(&raw)], &cancel, |_| panic!("mismatch confers no prefix")), Err(NativeProtocolPrefixRefusal::Mismatch { step: 0, member: actual }) if actual == member)
        );
    }
}

#[trace("FR-895-AC-56", "FR-895-AC-57", "FR-895-AC-59")]
#[test]
fn native_prefix_requires_original_budget_identity_policy_and_cancel_handle() {
    let world = world();
    let original_budget = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&original_budget), Some(&cancel));
    let foreign = budget(WORK, STORAGE);
    assert!(matches!(
        with_producer_native_protocol_prefix(&system, &foreign, 0, &[], &cancel, |_| ()),
        Err(NativeProtocolPrefixRefusal::ForeignBudget)
    ));
    let mut foreign_ceiling = original_budget.clone();
    foreign_ceiling.1.input_bytes -= 1;
    assert!(matches!(
        with_producer_native_protocol_prefix(&system, &foreign_ceiling, 0, &[], &cancel, |_| ()),
        Err(NativeProtocolPrefixRefusal::IdentityPolicy { .. })
    ));
    assert!(matches!(
        with_producer_native_protocol_prefix(
            &system,
            &original_budget,
            0,
            &[],
            &Cancel::new(),
            |_| ()
        ),
        Err(NativeProtocolPrefixRefusal::ForeignCancellation)
    ));
    let absent = original(&world, None, Some(&cancel));
    assert!(matches!(
        with_producer_native_protocol_prefix(&absent, &original_budget, 0, &[], &cancel, |_| ()),
        Err(NativeProtocolPrefixRefusal::MissingBudget)
    ));
    let absent = original(&world, Some(&original_budget), None);
    assert!(matches!(
        with_producer_native_protocol_prefix(&absent, &original_budget, 0, &[], &cancel, |_| ()),
        Err(NativeProtocolPrefixRefusal::MissingCancellation)
    ));
    let different_system = original(&world, Some(&original_budget), Some(&cancel))
        .with_identity_limits(IdentityLimits {
            input_bytes: original_budget.1.input_bytes - 1,
        });
    assert!(matches!(
        with_producer_native_protocol_prefix(
            &different_system,
            &original_budget,
            0,
            &[],
            &cancel,
            |_| ()
        ),
        Err(NativeProtocolPrefixRefusal::IdentityPolicy { .. })
    ));
    let mut subject = world.subject();
    subject.model.simulation.input = subject
        .model
        .simulation
        .input
        .clone()
        .with_reference_budget(Arc::clone(&original_budget.0), original_budget.1);
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("actual selected model");
    model.cancel_plan_with(&cancel);
    let selected_tso = ProtocolSystem::new(model, &subject, Tso::default())
        .expect("actual selected Tso owner")
        .with_identity_limits(original_budget.1);
    assert!(matches!(
        with_producer_native_protocol_prefix(
            &selected_tso,
            &original_budget,
            0,
            &[],
            &cancel,
            |_| panic!("unsupported owner must not execute as Sc")
        ),
        Err(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Unsupported(_)
        ))
    ));
}

#[trace("FR-895-AC-57")]
#[test]
fn native_prefix_preserves_preexisting_unpaid_charge_before_later_cancel() {
    let world = world();
    let original_budget = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&original_budget), Some(&cancel));
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "original-test-owner",
    };
    let (denied, consumed) = {
        let mut ledger = original_budget.0.lock().expect("original ledger");
        let denied = ledger
            .accounted_charge(
                NativeJoinChargeKind::Storage,
                u128::from(STORAGE) + 7,
                locus,
            )
            .expect_err("original storage refusal");
        (denied, ledger.consumed())
    };
    cancel.cancel(CancelCause::Deadline);
    let error =
        with_producer_native_protocol_prefix(&system, &original_budget, 0, &[], &cancel, |_| {
            panic!("unpaid prefix unavailable")
        })
        .expect_err("original refusal");
    assert!(
        matches!(error, NativeProtocolPrefixRefusal::Budget { denied: actual, consumed: actual_consumed, locus: Some(actual_locus), .. } if actual == denied && actual_consumed == consumed && actual_locus == locus)
    );
    assert_eq!(
        original_budget.0.lock().expect("ledger").consumed(),
        consumed
    );
}

#[trace("FR-895-AC-57")]
#[test]
fn native_prefix_preserves_requested_and_deadline_causes_without_new_spend() {
    let world = world();
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let original_budget = budget(WORK, STORAGE);
        let cancel = Cancel::new();
        let system = original(&world, Some(&original_budget), Some(&cancel));
        let consumed = original_budget.0.lock().expect("ledger").consumed();
        cancel.cancel(cause);
        assert!(
            matches!(with_producer_native_protocol_prefix(&system, &original_budget, 0, &[], &cancel, |_| panic!("cancelled prefix unavailable")), Err(NativeProtocolPrefixRefusal::Cancelled(actual)) if actual == cause)
        );
        assert_eq!(
            original_budget.0.lock().expect("ledger").consumed(),
            consumed
        );
    }
}

#[trace("FR-895-AC-57")]
#[test]
fn native_prefix_drops_ledger_guards_before_cancel_observer_and_callback() {
    use std::sync::atomic::{AtomicBool, Ordering};
    let world = world();
    let original_budget = budget(WORK, STORAGE);
    let armed = Arc::new(AtomicBool::new(false));
    let observed = Arc::new(AtomicBool::new(false));
    let cancel = Cancel::observing({
        let original = Arc::clone(&original_budget.0);
        let armed = Arc::clone(&armed);
        let observed = Arc::clone(&observed);
        move || {
            if armed.load(Ordering::SeqCst) {
                let _guard = original
                    .try_lock()
                    .expect("Cancel observer reacquires actual ledger");
                observed.store(true, Ordering::SeqCst);
            }
        }
    });
    let system = original(&world, Some(&original_budget), Some(&cancel));
    armed.store(true, Ordering::SeqCst);
    with_producer_native_protocol_prefix(&system, &original_budget, 0, &[], &cancel, |prefix| {
        assert!(prefix.checkpoint(0).is_some());
        let _guard = original_budget
            .0
            .try_lock()
            .expect("prefix callback reacquires actual ledger");
    })
    .expect("short original-ledger guards");
    assert!(observed.load(Ordering::SeqCst));
}

#[trace("FR-895-AC-56", "FR-895-AC-57", "FR-895-AC-58")]
#[test]
fn native_prefix_exact_original_limits_and_shared_spend_are_not_reset() {
    let world = world();
    let measured = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&measured), Some(&cancel));
    with_producer_native_protocol_prefix(&system, &measured, 0, &[], &cancel, |_| ())
        .expect("measure one original operation");
    let exact = measured.0.lock().expect("ledger").consumed();
    assert!(exact.work > 0 && exact.storage > 0);
    for (work, storage, expected) in [
        (exact.work, exact.storage, None),
        (
            exact.work - 1,
            exact.storage,
            Some(NativeJoinChargeKind::Work),
        ),
        (
            exact.work,
            exact.storage - 1,
            Some(NativeJoinChargeKind::Storage),
        ),
    ] {
        let allowance = budget(work, storage);
        let cancel = Cancel::new();
        let system = original(&world, Some(&allowance), Some(&cancel));
        let result =
            with_producer_native_protocol_prefix(&system, &allowance, 0, &[], &cancel, |_| ());
        if let Some(expected) = expected {
            assert!(
                matches!(result, Err(NativeProtocolPrefixRefusal::Budget { denied, .. }) if denied.kind == expected)
            );
        } else {
            result.expect("exact combined original allowance");
            assert_eq!(allowance.0.lock().expect("ledger").consumed(), exact);
            let repeated =
                with_producer_native_protocol_prefix(&system, &allowance, 0, &[], &cancel, |_| {
                    panic!("one operation cannot mint the second allowance")
                });
            assert!(matches!(
                repeated,
                Err(NativeProtocolPrefixRefusal::Budget { .. })
            ));
            assert!(allowance.0.lock().expect("ledger").first_unpaid().is_some());
        }
    }
}

#[trace("FR-895-AC-57")]
#[test]
fn native_prefix_preconsumed_work_and_storage_remain_spent() {
    let world = world();
    for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
        let allowance = budget(WORK, STORAGE);
        let cancel = Cancel::new();
        let system = original(&world, Some(&allowance), Some(&cancel));
        {
            let mut ledger = allowance.0.lock().expect("original ledger");
            let consumed = ledger.consumed();
            let rest = match kind {
                NativeJoinChargeKind::Work => WORK - consumed.work,
                NativeJoinChargeKind::Storage => STORAGE - consumed.storage,
            };
            ledger
                .accounted_charge(
                    kind,
                    u128::from(rest),
                    NativeJoinLocus {
                        source: NativeJoinLocusSource::Package,
                        form: "prior-original-work",
                    },
                )
                .expect("spend actual remaining allowance");
        }
        let result =
            with_producer_native_protocol_prefix(&system, &allowance, 0, &[], &cancel, |_| {
                panic!("spent allowance unavailable")
            });
        assert!(
            matches!(result, Err(NativeProtocolPrefixRefusal::Budget { denied, .. }) if denied.kind == kind)
        );
    }
}

#[trace("FR-895-AC-57")]
#[test]
fn native_prefix_original_poison_is_a_typed_stop() {
    let world = world();
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let handle = Arc::clone(&allowance.0);
    assert!(std::thread::spawn(move || {
        let _guard = handle.lock().expect("actual original ledger");
        panic!("poison original ledger");
    })
    .join()
    .is_err());
    cancel.cancel(CancelCause::Requested);
    assert!(matches!(
        with_producer_native_protocol_prefix(&system, &allowance, 0, &[], &cancel, |_| panic!(
            "poisoned prefix unavailable"
        )),
        Err(NativeProtocolPrefixRefusal::Poisoned)
    ));
}

#[trace("FR-895-AC-57")]
#[test]
fn native_prefix_cancellation_during_funded_projection_preserves_cause() {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    let world = world();
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let allowance = budget(WORK, STORAGE);
        let armed = Arc::new(AtomicBool::new(false));
        let count = Arc::new(AtomicUsize::new(0));
        let token = Arc::new(Mutex::new(None::<Cancel>));
        let cancel = Cancel::observing({
            let armed = Arc::clone(&armed);
            let count = Arc::clone(&count);
            let token = Arc::clone(&token);
            move || {
                if armed.load(Ordering::SeqCst) && count.fetch_add(1, Ordering::SeqCst) == 200 {
                    token
                        .lock()
                        .expect("original token holder")
                        .as_ref()
                        .expect("same actual token")
                        .cancel(cause);
                }
            }
        });
        *token.lock().expect("actual token") = Some(cancel.clone());
        let system = original(&world, Some(&allowance), Some(&cancel));
        armed.store(true, Ordering::SeqCst);
        assert!(
            matches!(with_producer_native_protocol_prefix(&system,&allowance,0,&[],&cancel,|_|panic!("cancelled visit confers no prefix")),Err(NativeProtocolPrefixRefusal::Cancelled(actual)) if actual==cause)
        );
        assert!(count.load(Ordering::SeqCst) > 200);
        *token.lock().expect("release original token holder") = None;
    }
}

#[trace("FR-895-AC-56", "FR-895-AC-59")]
#[test]
fn native_prefix_genuine_package_uses_same_raw_step_and_concrete_checkpoint() {
    with_source_and_genuine_package_native(|source, _, package, package_budget, cancel, _, _| {
        let (raw, expected_key) = raw_step(source, 0);
        with_producer_native_protocol_prefix(
            package,
            package_budget,
            0,
            &[read(&raw)],
            cancel,
            |prefix| {
                assert_eq!(prefix.len(), 1);
                assert_eq!(prefix.state_key(1), Some(&expected_key));
                assert_eq!(
                    crate::fill::v(
                        prefix
                            .checkpoint(0)
                            .expect("original package checkpoint")
                            .model(),
                        "c"
                    ),
                    0
                );
            },
        )
        .expect("source and genuine package share native matching and full keys");
    });
}

// Reuse the original genuine emission/supply fixture for native owner controls.
fn with_source_and_genuine_package_native(
    visit: impl FnOnce(
        &ProtocolSystem<'_, Sc>,
        &ReferenceBudget,
        &ProtocolSystem<'_, Sc>,
        &ReferenceBudget,
        &Cancel,
        &World,
        &filament_exact::NodeKey,
    ),
) {
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_eval::simulation::protocol::ResolvedMemory;
    use fsl_package::{AnalysisView, BarePackage, BareSupply, EmitLimits, V2ReadLimits};
    let world = world();
    let source_budget = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let source = original(&world, Some(&source_budget), Some(&cancel));
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .expect("genuine package emission");
    let mut native = world.subject();
    let admitted = fsl_package::read_evaluation_emission(
        &world.package,
        &emission,
        fsl_semantics::library::LibraryName::new(emission.package().name())
            .expect("library identity"),
        native.model.simulation.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("authentic admitted-package bytes; no source runtime fallback");
    let package_budget = budget(WORK, STORAGE);
    let identities = fsl_package::identity_rows(
        &emission,
        admitted.admitted(),
        &mut package_budget.0.lock().expect("original package ledger"),
    )
    .expect("authentic identity rows");
    let equality = fsl_package::equality_witness(
        &emission,
        admitted.admitted(),
        &mut package_budget.0.lock().expect("original package ledger"),
    )
    .expect("authentic equality witness");
    let bare = BarePackage::new(admitted.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut package_budget.0.lock().expect("original package ledger"),
        )
        .expect("actual package supply");
    let input = PackageModelInput::of_cancellable(
        &bare,
        native.model.simulation.packages,
        native.model.simulation.limits.normalization,
        &cancel,
        Some(&mut package_budget.0.lock().expect("original package ledger")),
    )
    .expect("genuine package model input")
    .with_reference_budget(Arc::clone(&package_budget.0), package_budget.1);
    native.model.simulation.input = input.input();
    native.memory = ResolvedMemory::resolve_package(
        &bare
            .protocol_execution_named("R")
            .expect("package protocol projection")
            .expect("R"),
        &[],
    )
    .expect("actual selected package memory");
    assert!(native.model.simulation.source_package().is_none());
    let model = ModelSystem::new(
        native.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("actual package model");
    model.cancel_plan_with(&cancel);
    let package = ProtocolSystem::new_package(model, &native, Sc)
        .expect("actual package protocol")
        .with_identity_limits(package_budget.1);
    assert!(package.model().input().source_package().is_none());
    let package_view = bare
        .protocol_execution_named("R")
        .expect("actual package protocol view")
        .expect("R");
    let package_key = bare
        .node_key(
            &package_view
                .controls
                .first()
                .expect("authored control")
                .node
                .node_id,
        )
        .expect("original admitted package control key");
    visit(
        &source,
        &source_budget,
        &package,
        &package_budget,
        &cancel,
        &world,
        &package_key,
    );
}

// An original engine graph supplies only genuine transitions/keys to the raw
// fixture. No state is imported into the prefix factory.
fn raw_path_to_business_effect(system: &ProtocolSystem<'_, Sc>) -> (Vec<Json>, u64) {
    let (reached, _) = crate::fill::reachable_with_workers(
        system,
        std::num::NonZeroUsize::new(1).expect("one fixture worker"),
    );
    let mut parents = vec![None; reached.len()];
    let mut pending = std::collections::VecDeque::from([0usize]);
    while let Some(at) = pending.pop_front() {
        for (edge, (transition, next)) in reached[at].steps.iter().enumerate() {
            if let Some(effect) = transition.business_effect() {
                let mut path = vec![(at, edge)];
                let mut before = at;
                while let Some((parent, edge)) = parents[before] {
                    path.push((parent, edge));
                    before = parent;
                }
                path.reverse();
                let raw = path.into_iter().map(|(at, edge)| {
                    let (transition, next) = &reached[at].steps[edge];
                    let key = system.encoded_state_key(&reached[*next].state, system.identity_limits()).expect("original full key");
                    let mut raw = serde_json::json!({
                        "transition": fsl_replay::shared_wire::protocol_transition_wire(transition).expect("original transition wire"),
                        "post_state": fsl_replay::shared_wire::StateLocus::from(&key),
                    });
                    if let Some(summary) = transition.finished_recovery_summary() {
                        raw["recovery_summary"] = serde_json::json!(summary);
                    }
                    if let Some(send) = transition.send_record() {
                        raw["send_record"] = fsl_replay::shared_wire::protocol_send_record_wire(send).expect("original send wire");
                    }
                    raw
                }).collect();
                return (raw, effect.instance());
            }
            if *next != 0 && parents[*next].is_none() {
                parents[*next] = Some((at, edge));
                pending.push_back(*next);
            }
        }
    }
    panic!("the original compensation fixture takes its authored Paid effect")
}

#[trace("FSpec-FR-737-AC-7", "FSpec-FR-736-AC-3")]
#[test]
fn native_prefix_getters_keep_original_template_record_and_finished_instance() {
    let world = World::new(&pay_by_role("scope"), &["c"], &[0]);
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let (reached, _) = crate::fill::reachable_with_workers(
        &system,
        std::num::NonZeroUsize::new(1).expect("one worker"),
    );
    let initial_instances = system
        .recording_instances(&reached[0].state)
        .collect::<Vec<_>>();
    assert_eq!(
        initial_instances.len(),
        1,
        "authored origin has one actual slot"
    );
    let origin = initial_instances[0];
    let declared = &world
        .package
        .checked()
        .protocol("R")
        .expect("original declaration")
        .obligations()
        .compensations()[0];
    let mut registered = false;
    let mut finished = false;
    let mut attempted = false;
    let mut unread_recovery = false;
    for before in &reached {
        for (transition, next) in &before.steps {
            if let Some(effect) = transition.business_effect() {
                assert_eq!(effect.instance(), origin);
                let rows = system
                    .recording_registrations(&reached[*next].state, origin)
                    .expect("effect's actual live instance");
                for row in rows {
                    let row = row.expect("original native template");
                    assert_eq!(row.template_index(), 0, "the fixture declares one template");
                    assert_eq!(row.template(), "R::Refund");
                    assert_eq!(row.effect_node(), effect.node());
                    assert_eq!(row.effect_node(), "Main/Paid");
                    assert_eq!(row.thread(), effect.path());
                    assert!(
                        row.template_identity().is_none(),
                        "the original source Program stores no checked template root"
                    );
                    registered = true;
                }
            }
            match transition.kind() {
                StepKind::CAttempt => {
                    assert_eq!(
                        system.recording_record_type(transition),
                        Some(declared.attempt_type())
                    );
                    assert!(
                        transition.binder_record().is_none(),
                        "encoded attempt record does not mint a retained Value"
                    );
                    attempted = true;
                }
                StepKind::CEnd => {
                    assert_eq!(
                        system.recording_record_type(transition),
                        Some(declared.recover().binder().value_type())
                    );
                    if transition.binder_record().is_none() {
                        unread_recovery = true;
                    }
                }
                StepKind::CExpire => assert!(system.recording_record_type(transition).is_none()),
                StepKind::Finish => {
                    assert_eq!(
                        system.recording_record_type(transition),
                        Some(&filament_exact::ValueType::Boolean)
                    );
                    assert_eq!(
                        transition.finished_recovery_summary(),
                        system.recording_recovery_summary(&before.state, origin)
                    );
                    assert!(
                        system
                            .recording_instances(&reached[*next].state)
                            .next()
                            .is_none(),
                        "Finish removes the genuine origin instance"
                    );
                    finished = true;
                }
                _ => {}
            }
            if transition.kind() != StepKind::Finish {
                assert!(transition.finished_recovery_summary().is_none());
            }
        }
    }
    assert!(
        registered && attempted && unread_recovery && finished,
        "real fixture covers registration, encoded attempt, unread recovery and Finish"
    );
}

#[trace("FR-895-AC-56", "FSpec-FR-737-AC-7")]
#[test]
fn native_prefix_path_comparison_keeps_original_thread_wire_and_rejects_foreign_fields() {
    let world = World::new(&pay_by_role("scope"), &["c"], &[0]);
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let (raw, origin) = raw_path_to_business_effect(&system);
    let steps = raw.iter().map(read).collect::<Vec<_>>();
    with_producer_native_protocol_prefix(&system, &allowance, 0, &steps, &cancel, |prefix| {
        let effect_step = prefix.len() - 1;
        let effect = prefix
            .transition(effect_step)
            .expect("actual effect")
            .business_effect()
            .expect("Paid effect");
        assert!(
            effect.path().steps.is_empty(),
            "authored Paid is on the root thread"
        );
        assert_eq!(effect.path().instance, origin);
        let path =
            serde_json::json!({"type":"thread-path", "instance":origin.to_string(), "steps":[]});
        assert_eq!(
            prefix.business_effect_path_matches(effect_step, &path),
            Ok(Some(true))
        );
        let mut different = path.clone();
        different["instance"] = Json::from((origin + 1).to_string());
        assert_eq!(
            prefix.business_effect_path_matches(effect_step, &different),
            Ok(Some(false))
        );
        let mut foreign = path.clone();
        foreign["foreign"] = Json::Bool(true);
        assert_eq!(
            prefix.business_effect_path_matches(effect_step, &foreign),
            Ok(Some(false))
        );
        let mut wrong_kind = path;
        wrong_kind["instance"] = Json::from(origin);
        assert_eq!(
            prefix.business_effect_path_matches(effect_step, &wrong_kind),
            Ok(Some(false))
        );
        assert_eq!(
            prefix.business_effect_path_matches(prefix.len(), &Json::Null),
            Ok(None)
        );
        let plain = (0..prefix.len())
            .find(|index| {
                prefix
                    .transition(*index)
                    .expect("step")
                    .business_effect()
                    .is_none()
            })
            .expect("original attempt before effect");
        assert_eq!(
            prefix.business_effect_path_matches(plain, &Json::Null),
            Ok(None)
        );
    })
    .expect("original funded path convention");
}

#[trace("FR-895-AC-56", "FR-895-AC-57")]
#[test]
fn native_prefix_path_comparison_keeps_original_callback_allowance_and_cancellation() {
    let world = World::new(&pay_by_role("scope"), &["c"], &[0]);
    for stop in 0..4 {
        let allowance = budget(WORK, STORAGE);
        let cancel = Cancel::new();
        let system = original(&world, Some(&allowance), Some(&cancel));
        let (raw, origin) = raw_path_to_business_effect(&system);
        let steps = raw.iter().map(read).collect::<Vec<_>>();
        let result = with_producer_native_protocol_prefix(
            &system,
            &allowance,
            0,
            &steps,
            &cancel,
            |prefix| {
                if stop < 2 {
                    let mut ledger = allowance.0.lock().expect("original callback ledger");
                    let consumed = ledger.consumed();
                    let (kind, remaining) = if stop == 0 {
                        (NativeJoinChargeKind::Work, WORK - consumed.work)
                    } else {
                        (NativeJoinChargeKind::Storage, STORAGE - consumed.storage)
                    };
                    ledger
                        .accounted_charge(
                            kind,
                            u128::from(remaining),
                            NativeJoinLocus {
                                source: NativeJoinLocusSource::Package,
                                form: "actual-callback-spend",
                            },
                        )
                        .expect("actual remaining allowance spent");
                } else {
                    cancel.cancel(if stop == 2 {
                        CancelCause::Requested
                    } else {
                        CancelCause::Deadline
                    });
                }
                let path = serde_json::json!({"type":"thread-path", "instance":origin.to_string(), "steps":[]});
                let inner = prefix.business_effect_path_matches(prefix.len() - 1, &path);
                assert!(inner.is_err(), "comparison keeps the original stop");
                // The caller cannot hide the same scope's latched refusal by
                // returning success after ignoring the comparison Result.
            },
        );
        match stop {
            0 => assert!(
                matches!(result, Err(NativeProtocolPrefixRefusal::Budget { denied, .. }) if denied.kind == NativeJoinChargeKind::Work)
            ),
            1 => assert!(
                matches!(result, Err(NativeProtocolPrefixRefusal::Budget { denied, .. }) if denied.kind == NativeJoinChargeKind::Storage)
            ),
            2 => assert!(matches!(
                result,
                Err(NativeProtocolPrefixRefusal::Cancelled(
                    CancelCause::Requested
                ))
            )),
            _ => assert!(matches!(
                result,
                Err(NativeProtocolPrefixRefusal::Cancelled(
                    CancelCause::Deadline
                ))
            )),
        }
    }
}

#[test]
#[trace("FR-895-AC-56", "FR-895-AC-57", "FSpec-FR-737-AC-7")]
fn native_prefix_codec_original_records_registration_and_reference_collection() {
    let body = pay_by_role("scope");
    let activation = "activate first (f: Boolean) when { f } { }";
    assert_eq!(body.matches(activation).count(), 1);
    let body = body.replace(activation,
        "capture refs: Set<M::Cell> = set[fwd]; capture numeric: Integer = 2; activate first (f: Boolean) when { f } { }");
    let effect = "effect Paid of Main::C";
    assert_eq!(body.matches(effect).count(), 1);
    let body = body.replace(
        effect,
        "event Numeric by w as (number: M::Level) { number = 2 }; effect Paid of Main::C",
    );
    let world = World::new(&body, &["c"], &[0]);
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let (raw, origin) = raw_path_to_business_effect(&system);
    let steps = raw.iter().map(read).collect::<Vec<_>>();
    with_producer_native_protocol_prefix(&system, &allowance, 0, &steps, &cancel, |prefix| {
        let numeric = (0..prefix.len()).filter_map(|i| prefix.transition(i))
            .find(|t| t.node() == Some("Main/Numeric")).expect("authored numeric event");
        assert!(prefix.wire_value_matches(numeric.record_encoding().expect("actual retained numeric record"),
            &serde_json::json!({"type":"integer","value":"2"})).expect("funded ordinary numeric owner"));
        let numeric_index = (0..prefix.len()).find(|&i| prefix.transition(i).is_some_and(|t| t.node() == Some("Main/Numeric"))).expect("matched numeric index");
        assert_eq!(prefix.bound_record_matches(numeric_index, &serde_json::json!({"type":"integer","value":"2"})).expect("actual borrowed Value owner"), Some(true));
        let control = system.recording_control_node(numeric).expect("actual control slot");
        let key = &world.package.checked().protocol_node_keys("R").expect("checked original keys").nodes()[&control];
        let projected = prefix.node_key_json(key).expect("same-scope shared node projection");
        assert!(projected.is_object());
        assert!(prefix.wire_value_matches(key, &projected).expect("actual shared NodeKey codec"));
        let row = system.recording_registrations(prefix.checkpoint(prefix.len()).expect("genuine effect checkpoint"), origin)
            .expect("original live instance").next().expect("authored registration").expect("genuine template");
        let registration = serde_json::json!({"type":"registration","template":"R::Refund",
            "thread":{"type":"thread-path","instance":origin.to_string(),"steps":[]},"ordinal":"0"});
        assert!(prefix.wire_value_matches(&row, &registration).expect("borrowed actual Registered codec"));
        let mut foreign = registration;
        foreign["ordinal"] = Json::from("1");
        assert!(!prefix.wire_value_matches(&row, &foreign).expect("different reusable slot"));
        let mut refs = false;
        let mut integer = false;
        for capture in row.captures() {
            prefix.admit_work(1).expect("original capture inspection");
            if capture.name() == "refs" {
                let bytes = filament_canonical::to_vec(capture.encoding(), filament_canonical::Limits::new(8_000_000)).expect("legacy actual capture codec oracle");
                let expected = fsl_replay::shared_wire::typed_value_wire(std::str::from_utf8(&bytes).expect("canonical UTF8")).expect("original shared collection/ref spelling");
                assert_eq!(expected["type"], "set");
                assert!(expected.to_string().contains("63"), "original c reference writes UTF8 hex, not native text");
                assert!(prefix.wire_value_matches(capture.encoding(), &expected).expect("same shared renderer"));
                refs = true;
            }
            if capture.name() == "numeric" {
                assert!(prefix.wire_value_matches(capture.encoding(), &serde_json::json!({"type":"integer","value":"2"})).expect("ordinary native numeric capture"));
                integer = true;
            }
        }
        assert!(refs && integer);
        let mut items = Vec::<u64>::new();
        prefix.reserve_items(&mut items, 2).expect("original capacity admission");
        items.extend([1, 2]);
        prefix.admit_owned_storage(1).expect("separate authentic caller logical transfer");
    }).expect("genuine native codec binding");
    let (reached, _) = crate::fill::reachable_with_workers(
        &system,
        std::num::NonZeroUsize::new(1).expect("one worker"),
    );
    let mut encoded_attempt = false;
    let mut finished = false;
    for before in &reached {
        for (transition, _) in &before.steps {
            if transition.kind() == StepKind::CAttempt {
                assert!(transition.binder_record().is_none());
                assert!(transition.record_encoding().is_some());
                encoded_attempt = true;
            }
            if transition.kind() == StepKind::CEnd && transition.binder_record().is_none() {
                assert!(
                    transition.record_encoding().is_none(),
                    "unread recovery does not fabricate Enc"
                );
            }
            if transition.kind() == StepKind::Finish {
                assert_eq!(
                    system.recording_control_node(transition),
                    world
                        .package
                        .checked()
                        .protocol("R")
                        .expect("R")
                        .finish()
                        .as_ref()
                        .map(|(node, _)| *node)
                );
                finished = true;
            }
        }
    }
    assert!(encoded_attempt && finished);
}

#[test]
#[trace("FR-895-AC-56", "FR-895-AC-57")]
fn native_prefix_codec_preparse_charge_preserves_actual_locus_and_original_stop() {
    let world = world();
    let allowance = budget(0, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(7),
        form: "recording-raw-prefix",
    };
    let denied = admit_native_protocol_charge(
        &system,
        &allowance,
        &cancel,
        NativeJoinChargeKind::Work,
        1,
        locus,
    )
    .expect_err("original zero allowance");
    assert!(
        matches!(denied, NativeProtocolPrefixRefusal::Budget { locus: Some(actual), .. } if actual == locus)
    );
    cancel.cancel(CancelCause::Requested);
    assert_eq!(
        admit_native_protocol_charge(
            &system,
            &allowance,
            &cancel,
            NativeJoinChargeKind::Storage,
            1,
            locus
        ),
        Err(denied),
        "first unpaid owner precedes later cancellation"
    );
    let fresh = budget(WORK, STORAGE);
    assert_eq!(
        admit_native_protocol_charge(
            &system,
            &fresh,
            &cancel,
            NativeJoinChargeKind::Work,
            1,
            locus
        ),
        Err(NativeProtocolPrefixRefusal::ForeignBudget)
    );
}

#[test]
#[trace("FR-895-AC-56", "FR-895-AC-57")]
fn native_prefix_codec_same_scope_admission_latches_cancel_before_capacity() {
    let world = world();
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let result =
        with_producer_native_protocol_prefix(&system, &allowance, 0, &[], &cancel, |prefix| {
            let mut list = Vec::<u64>::new();
            cancel.cancel(CancelCause::Requested);
            assert!(matches!(
                prefix.reserve_items(&mut list, 1),
                Err(NativeProtocolPrefixRefusal::Cancelled(
                    CancelCause::Requested
                ))
            ));
            assert_eq!(list.capacity(), 0, "no allocation after original stop");
            assert!(matches!(
                prefix.admit_owned_storage(1),
                Err(NativeProtocolPrefixRefusal::Cancelled(
                    CancelCause::Requested
                ))
            ));
        });
    assert!(
        matches!(
            result,
            Err(NativeProtocolPrefixRefusal::Cancelled(
                CancelCause::Requested
            ))
        ),
        "ignored callback refusal remains latched"
    );
}

#[test]
#[trace("FR-217-AC-11", "FR-895-AC-56", "FR-895-AC-57")]
fn native_prefix_reader_owned_step_preserves_original_shape_key_and_payload_ownership() {
    let world = world();
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let (mut raw, expected_key) = raw_step(&system, 0);
    raw["send_record"] =
        serde_json::json!({"retained":"original supplied payload, not native authority"});
    let expected =
        fsl_replay::read_protocol_step(&raw, "/lifecycle/prefix/7").expect("legacy shape reader");
    let transition_pointer = raw["transition"]["type"]
        .as_str()
        .expect("actual alphabet")
        .as_ptr();
    let send_pointer = raw["send_record"]["retained"]
        .as_str()
        .expect("original supplied text")
        .as_ptr();
    let read = fsl_replay::read_native_protocol_step_owned(
        &system,
        &allowance,
        &cancel,
        raw,
        "/lifecycle/prefix/7".into(),
        NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(7),
            form: "recording-prefix-read",
        },
    )
    .expect("funded original decoder/retention owner");
    assert_eq!(read.pointer(), expected.pointer());
    assert_eq!(read.transition(), expected.transition());
    assert_eq!(read.send_record(), expected.send_record());
    assert_eq!(read.post_state(), &expected_key);
    assert_eq!(
        read.transition()["type"]
            .as_str()
            .expect("moved transition")
            .as_ptr(),
        transition_pointer
    );
    assert_eq!(
        read.send_record().expect("moved send")["retained"]
            .as_str()
            .expect("moved original text")
            .as_ptr(),
        send_pointer
    );
    let guard = allowance.0.lock().expect("original ledger released");
    assert!(guard.consumed().work > 0 && guard.consumed().storage > 0);
}

#[test]
#[trace("FR-217-AC-11", "FR-895-AC-56", "FR-895-AC-57")]
fn native_prefix_reader_malformed_parity_and_first_denial_before_diagnostic() {
    let world = world();
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let valid =
        serde_json::json!({"transition":{"type":"protocol-transition"},"post_state":{"key":"W10"}});
    let mut unknown = valid.clone();
    unknown["unknown"] = Json::Null;
    let mut foreign = valid.clone();
    foreign["transition"]["type"] = Json::from("model-transition");
    let mut absent_type = valid.clone();
    absent_type["transition"] = serde_json::json!({});
    let mut invalid_key = valid.clone();
    invalid_key["post_state"]["key"] = Json::from("bad=padding");
    let mut unknown_key = valid.clone();
    unknown_key["post_state"]["extra"] = Json::Null;
    let mut absent_key = valid.clone();
    absent_key["post_state"] = serde_json::json!({});
    let mut wrong_key = valid.clone();
    wrong_key["post_state"]["key"] = Json::Bool(true);
    let mut wrong_transition = valid.clone();
    wrong_transition["transition"] = Json::Bool(false);
    let mut missing_transition = valid.clone();
    missing_transition
        .as_object_mut()
        .expect("wrapper")
        .remove("transition");
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(3),
        form: "recording-prefix-read",
    };
    for raw in [
        Json::Null,
        unknown,
        foreign,
        absent_type,
        invalid_key,
        unknown_key,
        absent_key,
        wrong_key,
        wrong_transition,
        missing_transition,
    ] {
        let expected = fsl_replay::read_protocol_step(&raw, "/lifecycle/prefix/3")
            .expect_err("authored malformed closed member");
        assert_eq!(
            fsl_replay::read_native_protocol_step_owned(
                &system,
                &allowance,
                &cancel,
                raw,
                "/lifecycle/prefix/3".into(),
                locus
            )
            .expect_err("same strict shape refusal"),
            NativeProtocolPrefixRefusal::StepWire(expected)
        );
    }
    // Base pointer is already escaped; only the raw unknown token is escaped.
    let base = "/lifecycle/already~1escaped/3";
    for in_state in [false, true] {
        let mut escaped = valid.clone();
        if in_state {
            escaped["post_state"]["f/x~y"] = Json::Null;
        } else {
            escaped["f/x~y"] = Json::Null;
        }
        let expected = fsl_replay::TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "unknown-member",
            pointer: format!(
                "{base}{}f~1x~0y",
                if in_state { "/post_state/" } else { "/" }
            ),
        };
        assert_eq!(
            fsl_replay::read_protocol_step(&escaped, base)
                .expect_err("legacy route applies RFC6901 token spelling once"),
            expected
        );
        assert_eq!(
            fsl_replay::read_native_protocol_step_owned(
                &system,
                &allowance,
                &cancel,
                escaped,
                base.into(),
                locus
            )
            .expect_err("same admitted raw-token spelling"),
            NativeProtocolPrefixRefusal::StepWire(expected)
        );
    }
    let no_storage = budget(WORK, 0);
    let storage_system = original(&world, Some(&no_storage), Some(&cancel));
    let mut unknown = valid;
    let name = "x".repeat(4096);
    unknown[name.clone()] = Json::Null;
    let denied = fsl_replay::read_native_protocol_step_owned(
        &storage_system,
        &no_storage,
        &cancel,
        unknown,
        "/p/3".into(),
        locus,
    )
    .expect_err("diagnostic bytes must be admitted before formatting");
    assert!(
        matches!(denied, NativeProtocolPrefixRefusal::Budget { denied, locus: Some(actual), .. }
        if denied.kind == NativeJoinChargeKind::Storage && denied.amount == ("/p/3".len()+1+name.len()) as u128 && actual == locus)
    );
    cancel.cancel(CancelCause::Requested);
    let stopped = fsl_replay::read_native_protocol_step_owned(
        &storage_system,
        &no_storage,
        &cancel,
        Json::Null,
        "/p/3".into(),
        locus,
    )
    .expect_err("original unpaid diagnostic precedes later cancellation");
    assert_eq!(stopped, denied);
}

#[test]
#[trace("FR-895-AC-56", "FR-895-AC-57")]
fn native_prefix_reader_node_text_and_plain_output_share_original_controls() {
    #[derive(serde::Serialize, filament_canonical::FixedShape)]
    struct Plain<'a> {
        label: &'a str,
        count: u64,
        ready: bool,
    }
    let world = world();
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let keys = world
        .package
        .checked()
        .protocol_node_keys("R")
        .expect("actual checked keys");
    let expected = keys
        .nodes()
        .values()
        .next()
        .expect("actual original control key");
    let text = serde_json::to_string(&fsl_foundation::node_wire::WireNodeId(expected.clone()))
        .expect("prepare genuine raw node fixture outside reader");
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(5),
        form: "recording-node-read",
    };
    assert_eq!(
        fsl_replay::read_native_protocol_node_key(&system, &allowance, &cancel, &text, locus)
            .expect("original budgeted node text owner"),
        *expected
    );
    assert!(matches!(
        fsl_replay::read_native_protocol_node_key(&system, &allowance, &cancel, "{}", locus),
        Err(NativeProtocolPrefixRefusal::NodeWire(_))
    ));
    let output = fsl_replay::project_native_protocol_output(
        &system,
        &allowance,
        &cancel,
        &Plain {
            label: "actual plain output",
            count: 7,
            ready: true,
        },
        locus,
    )
    .expect("same original funded canonical sink and JSON builder");
    assert_eq!(
        output,
        serde_json::json!({"label":"actual plain output","count":7,"ready":true})
    );
    let short = budget(0, STORAGE);
    let short_system = original(&world, Some(&short), Some(&cancel));
    let denied =
        fsl_replay::read_native_protocol_node_key(&short_system, &short, &cancel, &text, locus)
            .expect_err("original allowance before parser");
    assert!(
        matches!(denied, NativeProtocolPrefixRefusal::Budget { locus: Some(actual), .. } if actual == locus)
    );
    assert_eq!(
        fsl_replay::project_native_protocol_output(
            &short_system,
            &short,
            &cancel,
            &Plain {
                label: "unpaid",
                count: 0,
                ready: false
            },
            locus
        ),
        Err(denied)
    );
    cancel.cancel(CancelCause::Deadline);
    assert!(matches!(
        fsl_replay::read_native_protocol_node_key(&system, &allowance, &cancel, &text, locus),
        Err(NativeProtocolPrefixRefusal::Cancelled(
            CancelCause::Deadline
        ))
    ));
}

#[test]
#[trace("FR-895-AC-54", "FR-895-AC-55", "FR-895-AC-57", "FR-895-AC-58")]
fn native_prefix_json_payload_ownership_preserves_original_ledger_and_token() {
    let world = world();
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let payload: Json = serde_json::from_str(r#"{"record":[123456789012345678901234567890,"actual retained field"],"clock":{"seen":true}}"#).expect("original owned JSON fields");
    let original_text = payload["record"][1]
        .as_str()
        .expect("owned string")
        .as_ptr();
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(8),
        form: "recording-retained-json",
    };
    admit_native_protocol_json_ownership(&system, &allowance, &cancel, &payload, locus)
        .expect("original pre-prefix logical payload ownership");
    let before_read = allowance
        .0
        .lock()
        .expect("original private session ledger")
        .consumed();
    admit_recording_read_charge(&allowance, &cancel, NativeJoinChargeKind::Work, 1, locus)
        .expect("resource-only contextual read requires no reconstructed system");
    let after_read = allowance
        .0
        .lock()
        .expect("charge releases original ledger")
        .consumed();
    assert_eq!(after_read.work, before_read.work + 1);
    assert_eq!(after_read.storage, before_read.storage);
    with_producer_native_protocol_prefix(&system, &allowance, 0, &[], &cancel, |prefix| {
        let before = allowance
            .0
            .lock()
            .expect("original ledger released")
            .consumed();
        prefix
            .admit_json_ownership(&payload)
            .expect("same callback scope, no new ledger");
        let after = allowance
            .0
            .lock()
            .expect("visitor drops original ledger guard")
            .consumed();
        assert!(after.work > before.work && after.storage > before.storage);
        assert_eq!(
            payload["record"][1]
                .as_str()
                .expect("still owned by input")
                .as_ptr(),
            original_text,
            "metadata admission neither moves nor clones JSON"
        );
    })
    .expect("authentic callback owner");
    for (work, storage, expected) in [
        (0, STORAGE, NativeJoinChargeKind::Work),
        (WORK, 0, NativeJoinChargeKind::Storage),
    ] {
        let short = budget(work, storage);
        let short_system = original(&world, Some(&short), Some(&cancel));
        let denied =
            admit_native_protocol_json_ownership(&short_system, &short, &cancel, &payload, locus)
                .expect_err("original owner allowance bounds payload inspection/transfer");
        assert!(
            matches!(denied, NativeProtocolPrefixRefusal::Budget { denied, locus: Some(actual), .. } if denied.kind == expected && actual == locus)
        );
        assert_eq!(admit_recording_read_charge(&short, &cancel, NativeJoinChargeKind::Storage, 0,
            NativeJoinLocus { source: NativeJoinLocusSource::AdapterRow(999), form: "later-contextual-read" }), Err(denied),
            "private resource-only repeated calls preserve the original first unpaid charge and locus");
    }
    let foreign = budget(WORK, STORAGE);
    assert_eq!(
        admit_native_protocol_json_ownership(&system, &foreign, &cancel, &payload, locus),
        Err(NativeProtocolPrefixRefusal::ForeignBudget)
    );
    cancel.cancel(CancelCause::Deadline);
    assert!(matches!(
        admit_recording_read_charge(&allowance, &cancel, NativeJoinChargeKind::Work, 1, locus),
        Err(NativeProtocolPrefixRefusal::Cancelled(
            CancelCause::Deadline
        ))
    ));
    assert!(matches!(
        admit_native_protocol_json_ownership(&system, &allowance, &cancel, &payload, locus),
        Err(NativeProtocolPrefixRefusal::Cancelled(
            CancelCause::Deadline
        ))
    ));
}

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-58")]
fn native_prefix_recording_read_clone_preserves_owned_numeric_families_and_controls() {
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    // This is an already-owned immutable input. Its numbers were constructed
    // by the original input owner, before resource-only materialization.
    let original: Json = serde_json::from_str(r#"{"numbers":[0,-1,18446744073709551615,-9223372036854775808,123456789012345678901234567890.125e+99,1.2300e-99999,-0,1E+009],"plain":"original owned result"}"#).expect("actual owned numeric families");
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(6),
        form: "recording-read-result",
    };
    let fresh = fsl_replay::clone_recording_read_json(&allowance, &cancel, &original, locus)
        .expect("same admitted walker clones owned number buffers without parsing");
    assert_eq!(fresh, original);
    for (source, copied) in original["numbers"]
        .as_array()
        .expect("source array")
        .iter()
        .zip(fresh["numbers"].as_array().expect("fresh array"))
    {
        let (Json::Number(source), Json::Number(copied)) = (source, copied) else {
            panic!("original/fresh numeric family")
        };
        assert_eq!(
            copied.as_str(),
            source.as_str(),
            "the original owned spelling survives, including large/exponent/fractional forms"
        );
        assert_ne!(
            copied.as_str().as_ptr(),
            source.as_str().as_ptr(),
            "fresh ownership copies the original buffer rather than aliasing it"
        );
    }
    for (work, storage, expected) in [
        (0, STORAGE, NativeJoinChargeKind::Work),
        (WORK, 0, NativeJoinChargeKind::Storage),
    ] {
        let short = budget(work, storage);
        let denied = fsl_replay::clone_recording_read_json(&short, &cancel, &original, locus)
            .expect_err("original allowance before materialization");
        assert!(
            matches!(denied, NativeProtocolPrefixRefusal::Budget { denied, locus: Some(actual), .. } if denied.kind == expected && actual == locus)
        );
    }
    cancel.cancel(CancelCause::Deadline);
    assert!(matches!(
        fsl_replay::clone_recording_read_json(&allowance, &cancel, &original, locus),
        Err(NativeProtocolPrefixRefusal::Cancelled(
            CancelCause::Deadline
        ))
    ));
}

#[test]
#[trace("FR-895-AC-56", "FR-895-AC-57")]
fn native_prefix_supplied_value_bridge_compares_typed_native_records() {
    let body = pay_by_role("scope").replace(
        "effect Paid of Main::C",
        "event Numeric by w as (number: M::Level) { number = 2 }; effect Paid of Main::C",
    );
    let world = World::new(&body, &["c"], &[0]);
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let (raw, _) = raw_path_to_business_effect(&system);
    let steps = raw.iter().map(read).collect::<Vec<_>>();
    with_producer_native_protocol_prefix(&system, &allowance, 0, &steps, &cancel, |prefix| {
        let index = (0..prefix.len())
            .find(|&index| {
                prefix
                    .transition(index)
                    .is_some_and(|transition| transition.node() == Some("Main/Numeric"))
            })
            .expect("authored numeric event");
        let actual = prefix
            .transition(index)
            .expect("matched event")
            .record_encoding()
            .expect("genuine retained record");
        let two = filament_exact::Value::Integer(filament_exact::Integer::from(2_i64));
        let three = filament_exact::Value::Integer(filament_exact::Integer::from(3_i64));
        assert!(prefix
            .supplied_value_matches(actual, &two)
            .expect("same typed integer"));
        assert!(!prefix
            .supplied_value_matches(actual, &three)
            .expect("different mathematical value"));
        assert!(!prefix
            .supplied_value_matches(actual, &filament_exact::Value::Boolean(true))
            .expect("typed distinction"));
        assert_eq!(
            prefix
                .bound_supplied_value_matches(index, &two)
                .expect("actual original binder"),
            Some(true)
        );
        assert_eq!(
            prefix
                .bound_supplied_value_matches(index, &three)
                .expect("different binder value"),
            Some(false)
        );
        assert_eq!(
            prefix
                .bound_supplied_value_matches(prefix.len(), &two)
                .expect("no invented binder"),
            None
        );
    })
    .expect("original typed bridge");
}

#[test]
#[trace("FR-895-AC-56", "FR-895-AC-57")]
fn native_prefix_supplied_value_reference_resolves_authentic_members_and_rejects_spoofs() {
    let world = world();
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let system = original(&world, Some(&allowance), Some(&cancel));
    let model = system.model().reference_model();
    let declared = model
        .type_identity(&crate::fill::key("Cell"))
        .expect("original Cell");
    let unrelated = model
        .type_identity(&crate::fill::key("Idle"))
        .expect("original unrelated Idle universe");
    let expected = model
        .object_reference(&crate::fill::key("Cell"), "c")
        .expect("original authored member oracle");
    with_producer_native_protocol_prefix(&system, &allowance, 0, &[], &cancel, |prefix| {
        assert_eq!(
            prefix
                .recording_reference(
                    &fsl_semantics::model::key::PopulationKey::decode(
                        "ix://test/fill/cells".to_owned(),
                    ),
                    "c",
                    &declared,
                )
                .expect("original membership"),
            Some(expected)
        );
        for (population, key, object_type) in [
            (
                fsl_semantics::model::key::PopulationKey::decode("cells".to_owned()),
                "c",
                &declared,
            ),
            (
                fsl_semantics::model::key::PopulationKey::decode("ix://foreign/cells".to_owned()),
                "c",
                &declared,
            ),
            (
                fsl_semantics::model::key::PopulationKey::decode("ix://test/fill/cells".to_owned()),
                "foreign",
                &declared,
            ),
            (
                fsl_semantics::model::key::PopulationKey::decode("ix://test/fill/cells".to_owned()),
                "c",
                &unrelated,
            ),
            (
                fsl_semantics::model::key::PopulationKey::decode("ix://test/fill/idles".to_owned()),
                "c",
                &declared,
            ),
        ] {
            assert_eq!(
                prefix
                    .recording_reference(&population, key, object_type)
                    .expect("typed nonmembership"),
                None
            );
        }
    })
    .expect("authentic model resolver");
}

#[test]
#[trace("FR-895-AC-56", "FR-895-AC-57", "FR-895-AC-58")]
fn native_prefix_supplied_value_bridge_keeps_original_work_storage_and_cancel() {
    let world = world();
    for reference in [false, true] {
        for stop in 0..4 {
            let allowance = budget(WORK, STORAGE);
            let cancel = Cancel::new();
            let system = original(&world, Some(&allowance), Some(&cancel));
            let declared = system
                .model()
                .reference_model()
                .type_identity(&crate::fill::key("Cell"))
                .expect("original type");
            let result = with_producer_native_protocol_prefix(
                &system,
                &allowance,
                0,
                &[],
                &cancel,
                |prefix| {
                    if stop < 2 {
                        let mut ledger = allowance.0.lock().expect("released original ledger");
                        let consumed = ledger.consumed();
                        let (kind, remaining) = if stop == 0 {
                            (NativeJoinChargeKind::Work, WORK - consumed.work)
                        } else {
                            (NativeJoinChargeKind::Storage, STORAGE - consumed.storage)
                        };
                        ledger
                            .accounted_charge(
                                kind,
                                u128::from(remaining),
                                NativeJoinLocus {
                                    source: NativeJoinLocusSource::AdapterRow(4),
                                    form: "actual-supplied-value-callback-spend",
                                },
                            )
                            .expect("spend actual remaining allowance");
                    } else {
                        cancel.cancel(if stop == 2 {
                            CancelCause::Requested
                        } else {
                            CancelCause::Deadline
                        });
                    }
                    if reference {
                        assert!(prefix
                            .recording_reference(
                                &fsl_semantics::model::key::PopulationKey::decode(
                                    "ix://test/fill/cells".to_owned(),
                                ),
                                "c",
                                &declared,
                            )
                            .is_err());
                    } else {
                        // NodeKey supplies an original funded native Encode owner;
                        // denial must happen before constructing supplied Value bytes.
                        let node = world
                            .package
                            .checked()
                            .protocol_node_keys("R")
                            .expect("original keys")
                            .nodes()
                            .values()
                            .next()
                            .expect("held original node");
                        assert!(prefix
                            .supplied_value_matches(node, &filament_exact::Value::Boolean(true))
                            .is_err());
                    }
                },
            );
            match stop {
                0 => assert!(
                    matches!(result, Err(NativeProtocolPrefixRefusal::Budget { denied, .. }) if denied.kind == NativeJoinChargeKind::Work)
                ),
                1 => assert!(
                    matches!(result, Err(NativeProtocolPrefixRefusal::Budget { denied, .. }) if denied.kind == NativeJoinChargeKind::Storage)
                ),
                2 => assert!(matches!(
                    result,
                    Err(NativeProtocolPrefixRefusal::Cancelled(
                        CancelCause::Requested
                    ))
                )),
                _ => assert!(matches!(
                    result,
                    Err(NativeProtocolPrefixRefusal::Cancelled(
                        CancelCause::Deadline
                    ))
                )),
            }
        }
    }
}

#[test]
#[trace("FR-286-AC-26", "FR-286-AC-32", "FR-895-AC-57", "FR-895-AC-58")]
fn native_prefix_recording_number_hints_keep_canonical_causes_and_original_controls() {
    let text = br#"{"rows":[{"value":9007199254740993},{"value":1.50}]}"#;
    let original: Json = serde_json::from_slice(text).unwrap();
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(3),
        form: "recording-read-materialize",
    };
    let allowance = budget(WORK, STORAGE);
    let cancel = Cancel::new();
    let actual = fsl_replay::materialize_recording_read_json(
        &allowance, &cancel, text, 8_000_000, &original, locus,
    )
    .expect("one funded canonical read and original number clones");
    assert_eq!(
        actual["rows"][0]["value"].as_number().unwrap().as_str(),
        "9007199254740993"
    );
    assert_eq!(
        actual["rows"][1]["value"].as_number().unwrap().as_str(),
        "1.50"
    );
    let duplicate = fsl_replay::materialize_recording_read_json(
        &allowance,
        &cancel,
        br#"{"x":1,"x":2}"#,
        8_000_000,
        &original,
        locus,
    );
    assert!(
        matches!(duplicate,Err(NativeProtocolPrefixRefusal::JsonRead(filament_canonical::ReadError::DuplicateName { pointer, .. })) if pointer == "/x")
    );
    let nonfinite = fsl_replay::materialize_recording_read_json(
        &allowance,
        &cancel,
        br#"{"x":1e400}"#,
        8_000_000,
        &original,
        locus,
    );
    assert!(
        matches!(nonfinite,Err(NativeProtocolPrefixRefusal::JsonRead(filament_canonical::ReadError::NumberOutOfRange { pointer, lexeme, .. })) if pointer == "/x" && lexeme == "1e400")
    );
    let capped = fsl_replay::materialize_recording_read_json(
        &allowance,
        &cancel,
        text,
        (text.len() - 1) as u64,
        &original,
        locus,
    );
    assert!(matches!(
        capped,
        Err(NativeProtocolPrefixRefusal::JsonRead(
            filament_canonical::ReadError::Limit(_)
        ))
    ));
    // The canonical spelling of the same value returns the original token.
    let canonical = br#"{"rows":[{"value":9007199254740993},{"value":1.5}]}"#;
    let restored = fsl_replay::materialize_recording_read_json(
        &allowance, &cancel, canonical, 8_000_000, &original, locus,
    )
    .expect("a canonical spelling of the original number is accepted");
    assert_eq!(
        restored["rows"][1]["value"].as_number().unwrap().as_str(),
        "1.50"
    );
    let changed = br#"{"rows":[{"value":9007199254740993},{"value":1.25}]}"#;
    assert!(
        matches!(fsl_replay::materialize_recording_read_json(&allowance,&cancel,changed,8_000_000,&original,locus),Err(NativeProtocolPrefixRefusal::NumberHintMismatch { pointer }) if pointer == "/rows/1/value")
    );
    for (work, storage, kind) in [
        (0, STORAGE, NativeJoinChargeKind::Work),
        (WORK, 0, NativeJoinChargeKind::Storage),
    ] {
        let short = budget(work, storage);
        let token = Cancel::new();
        let error = fsl_replay::materialize_recording_read_json(
            &short, &token, text, 8_000_000, &original, locus,
        )
        .expect_err("actual original first denial");
        assert!(
            matches!(&error,NativeProtocolPrefixRefusal::Budget { denied,.. } if denied.kind == kind)
        );
        token.cancel(CancelCause::Requested);
        assert_eq!(
            fsl_replay::materialize_recording_read_json(
                &short, &token, text, 8_000_000, &original, locus
            ),
            Err(error),
            "original first unpaid precedes later cancellation"
        );
    }
    let read_limited = budget(WORK, STORAGE);
    {
        let mut ledger = read_limited.0.lock().expect("original IR reader ledger");
        let _ = filament_contract_model::CheckedPackageV2::read_with_budget(
            b"{}",
            filament_contract_model::CheckedPackageReadLimits::bounded(),
            &filament_contract_model::CheckedPackageEvidence::new(),
            &mut ledger,
        );
        assert!(
            ledger.first_unpaid_read_storage().is_some(),
            "original strict V2 owner latched its own read-storage refusal"
        );
    }
    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    assert!(
        matches!(
            fsl_replay::materialize_recording_read_json(
                &read_limited,
                &cancelled,
                b"malformed",
                8_000_000,
                &original,
                locus
            ),
            Err(NativeProtocolPrefixRefusal::ReadStorage { .. })
        ),
        "preexisting IR read-storage failure precedes cancel and malformed JSON"
    );
    let poisoned = budget(WORK, STORAGE);
    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _guard = poisoned.0.lock().unwrap();
        panic!("actual original ledger poison");
    }));
    assert_eq!(
        fsl_replay::materialize_recording_read_json(
            &poisoned,
            &cancelled,
            b"malformed",
            8_000_000,
            &original,
            locus
        ),
        Err(NativeProtocolPrefixRefusal::Poisoned)
    );
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let fresh = budget(WORK, STORAGE);
        let token = Cancel::new();
        token.cancel(cause);
        assert!(
            matches!(fsl_replay::materialize_recording_read_json(&fresh,&token,text,8_000_000,&original,locus),Err(NativeProtocolPrefixRefusal::Cancelled(actual)) if actual==cause)
        );
        assert_eq!(fresh.0.lock().unwrap().consumed().work, 0);
        assert_eq!(fresh.0.lock().unwrap().consumed().storage, 0);
    }
}

#[test]
#[trace("FR-895-AC-56", "FR-895-AC-57", "FR-895-AC-58")]
fn native_prefix_node_text_source_package_roundtrip_and_original_first_denial() {
    for denied_kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
        with_source_and_genuine_package_native(
            |source, source_budget, package, package_budget, cancel, world, package_key| {
                let source_key = world
                    .package
                    .checked()
                    .protocol_node_keys("R")
                    .expect("original checked control keys")
                    .nodes()
                    .values()
                    .find(|key| *key == package_key)
                    .expect("genuine emitted package control retains its original source key");
                let expected = serde_json::to_string(&fsl_foundation::node_wire::WireNodeId(
                    source_key.clone(),
                ))
                .expect("existing shared node wire fixture outside new owner boundary");
                let locus = NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(9),
                    form: "original-deciding-element-node-text",
                };
                let cases = [
                    (source, source_budget, source_key),
                    (package, package_budget, package_key),
                ];
                let mut errors = Vec::new();
                for (system, allowance, key) in cases {
                    let actual = fsl_replay::project_native_protocol_node_text(
                        system, allowance, cancel, key, locus,
                    )
                    .expect("funded original node text");
                    assert_eq!(actual, expected);
                    assert_eq!(
                        fsl_replay::read_native_protocol_node_key(
                            system, allowance, cancel, &actual, locus
                        )
                        .expect("original sibling node reader roundtrip"),
                        *key
                    );
                    let mut ledger = allowance.0.lock().expect("codec released original ledger");
                    let consumed = ledger.consumed();
                    let remaining = match denied_kind {
                        NativeJoinChargeKind::Work => WORK - consumed.work,
                        NativeJoinChargeKind::Storage => STORAGE - consumed.storage,
                    };
                    ledger
                        .accounted_charge(denied_kind, u128::from(remaining), locus)
                        .expect("spend actual original remaining allowance");
                    drop(ledger);
                    let failure = fsl_replay::project_native_protocol_node_text(
                        system, allowance, cancel, key, locus,
                    )
                    .expect_err("funded codec stops at original next unpaid request");
                    assert!(
                        matches!(&failure, NativeProtocolPrefixRefusal::Budget { denied, locus: Some(actual), .. }
                        if denied.kind == denied_kind && *actual == locus)
                    );
                    errors.push(failure);
                }
                cancel.cancel(CancelCause::Requested);
                for ((system, allowance, key), failure) in cases.into_iter().zip(errors) {
                    assert_eq!(
                        fsl_replay::project_native_protocol_node_text(
                            system, allowance, cancel, key, locus
                        ),
                        Err(failure),
                        "original first unpaid remains before later cancellation"
                    );
                }
            },
        );
    }
}

#[test]
#[trace("FR-896-AC-12", "FR-895-AC-58")]
fn recording_root_witness_codec_preserves_actual_source_package_caller_root() {
    use fsl_replay::protocol_analysis::{AssessedRoot, AssessedRootDraft};
    with_source_and_genuine_package_native(
        |source, source_budget, package, package_budget, cancel, world, key| {
            let reference = source
                .model()
                .reference_model()
                .object_reference(&crate::fill::key("Cell"), "c")
                .expect("actual original model member");
            let checked_keys = world
                .package
                .checked()
                .protocol_node_keys("R")
                .expect("original checked control keys");
            let source_key = checked_keys
                .nodes()
                .values()
                .find(|candidate| *candidate == key)
                .expect("actual package key belongs to the checked protocol");
            let expected_node =
                serde_json::to_string(&fsl_foundation::node_wire::WireNodeId(source_key.clone()))
                    .expect("existing original structural node codec");
            for (system, allowance) in [(source, source_budget), (package, package_budget)] {
                let locus = NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(11),
                    form: "recording-caller-root-witness",
                };
                assert!(native_protocol_recording_root_matches(
                    system, allowance, cancel, &reference, locus
                )
                .unwrap());
                let mut original_node = None;
                for observed in &world.initial {
                    // This is actual caller input authoring from the existing
                    // fixture's declared snapshot; it grants no native coverage.
                    let draft = AssessedRootDraft {
                        observation: Some(fsl_replay::ObservationIdentity {
                            authority: observed.authority.clone(),
                            identity: observed.identity.clone(),
                        }),
                        object: Some(reference.clone()),
                    };
                    let expected_path = fsl_replay::RuntimeValuePath {
                        observation: draft
                            .observation
                            .clone()
                            .expect("authored caller observation"),
                        subject: fsl_replay::ValuePathSubject::Object(reference.clone()),
                        steps: Vec::new(),
                    };
                    let path_json = |path: &fsl_replay::RuntimeValuePath| {
                        fsl_replay::runtime_value_path_json(
                            path,
                            Some(&mut fsl_foundation::budget::OutputAdmission::new(
                                fsl_foundation::budget::OutputAdmissionLimits {
                                    work_units: u64::MAX,
                                    output_bytes: u64::MAX,
                                },
                            )),
                        )
                        .expect("the admitted runtime path serializes")
                    };
                    for position in [Some(1), None] {
                        // Optional position is a representation check; eligibility
                        // for closed absence belongs to the native assessment.
                        let owned = fsl_replay::protocol_analysis::copy_assessed_root_funded(
                            &draft, system, allowance, cancel, locus,
                        )
                        .unwrap();
                        let record = AssessedRoot::new(Some(owned))
                            .unwrap()
                            .recording_record_funded(
                                key, position, system, allowance, cancel, locus,
                            )
                            .unwrap();
                        let wire = record
                            .recording_wire_funded(system, allowance, cancel, locus)
                            .unwrap();
                        assert_eq!(wire["value_path"], path_json(&expected_path));
                        if position.is_some() {
                            assert_eq!(wire["trace_position"], "1");
                        } else {
                            assert!(wire.get("trace_position").is_none());
                        }
                        assert_eq!(wire["deciding_element"], expected_node);
                        if let Some(node) = &original_node {
                            assert_eq!(wire["deciding_element"], *node);
                        }
                        original_node = Some(wire["deciding_element"].clone());
                        let mut path_owner = fsl_foundation::budget::OutputAdmission::new(
                            fsl_foundation::budget::OutputAdmissionLimits {
                                work_units: u64::MAX,
                                output_bytes: u64::MAX,
                            },
                        );
                        assert!(fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
                            &record.value_path,
                            &expected_path,
                            &mut path_owner,
                        )
                        .expect("the comparison owner admits typed path equality"));
                        assert!(record.value_path.steps.is_empty());
                        assert!(expected_path.steps.is_empty());
                        assert_eq!(
                            record.deciding_element,
                            fsl_replay::DecidingElement::Protocol(expected_node.clone())
                        );
                    }
                }
            }
        },
    );
}

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-58")]
fn recording_root_witness_codec_stops_on_original_denial_before_later_cancel() {
    use fsl_replay::protocol_analysis::AssessedRootDraft;
    for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
        with_source_and_genuine_package_native(
            |source, source_budget, package, package_budget, cancel, world, _| {
                let reference = source
                    .model()
                    .reference_model()
                    .object_reference(&crate::fill::key("Cell"), "c")
                    .unwrap();
                let observed = &world.initial[0];
                let draft = AssessedRootDraft {
                    observation: Some(fsl_replay::ObservationIdentity {
                        authority: observed.authority.clone(),
                        identity: observed.identity.clone(),
                    }),
                    object: Some(reference),
                };
                let locus = NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(11),
                    form: "recording-caller-root-witness",
                };
                let cases = [(source, source_budget), (package, package_budget)];
                let mut errors = Vec::new();
                for (system, allowance) in cases {
                    let mut ledger = allowance.0.lock().unwrap();
                    let consumed = ledger.consumed();
                    let remaining = match kind {
                        NativeJoinChargeKind::Work => WORK - consumed.work,
                        NativeJoinChargeKind::Storage => STORAGE - consumed.storage,
                    };
                    ledger
                        .accounted_charge(kind, u128::from(remaining), locus)
                        .unwrap();
                    drop(ledger);
                    let error = fsl_replay::protocol_analysis::copy_assessed_root_funded(
                        &draft, system, allowance, cancel, locus,
                    )
                    .unwrap_err();
                    assert!(
                        matches!(&error,NativeProtocolPrefixRefusal::Budget{denied,locus:Some(actual),..} if denied.kind==kind && *actual==locus)
                    );
                    errors.push(error);
                }
                cancel.cancel(CancelCause::Deadline);
                for ((system, allowance), expected) in cases.into_iter().zip(errors) {
                    assert_eq!(
                        fsl_replay::protocol_analysis::copy_assessed_root_funded(
                            &draft, system, allowance, cancel, locus
                        )
                        .unwrap_err(),
                        expected
                    );
                }
            },
        );
    }
}
