// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-subject bounded prefixes; no imported native state or counterexample.

use super::*;
use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::CancelCause;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_engine_protocol::protocol_analysis::with_producer_native_protocol_prefix;
use fsl_eval::simulation::{model::ReferenceBudget, InitialStream};
use fsl_replay::protocol_analysis::{
    admit_native_protocol_json_ownership, admit_native_protocol_work, admit_recording_read_work,
    native_protocol_recording_root_matches,
};
use fsl_replay::{
    NativeProtocolPrefixMember, NativeProtocolPrefixRefusal, SeparatingWitnessRecordWire,
};
use fsl_replay_base::test_support::prelude::{
    fixture_integer_value, fixture_path_equal, FixtureContext,
};
use std::sync::{Arc, Mutex};

const VISITS: u64 = 1_000_000_000;
const STORAGE: u64 = 1_000_000_000;
fn budget(visits: u64, storage: u64) -> ReferenceBudget {
    let fixture = FixtureContext::new();
    let owner = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, storage);
    (
        Arc::new(Mutex::new(
            NativeJoinBudget::new(visits, storage).with_execution(fixture.bounds(), &owner),
        )),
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
fn original<'a>(world: &'a World, budget: Option<&ReferenceBudget>) -> ProtocolSystem<'a, Sc> {
    let mut subject = world.subject();
    if let Some((budget, identity)) = budget {
        subject.model.simulation.input = subject
            .model
            .simulation
            .input
            .clone()
            .with_reference_budget(Arc::clone(budget), *identity);
    }
    let fixture = FixtureContext::new();
    let bounds = match budget {
        Some((budget, _)) => budget.lock().expect("original owner").bounds().clone(),
        None => fixture.bounds().clone(),
    };
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let model =
        ModelSystem::new(subject.model.simulation.clone(), &mut ctx).expect("real fixture model");
    let mut system =
        ProtocolSystem::new(model, &subject, Sc, &mut ctx).expect("real fixture protocol");
    if let Some((_, identity)) = budget {
        system = system.with_identity_limits(*identity);
    }
    system
}
fn raw_step(
    system: &ProtocolSystem<'_, Sc>,
    initial: usize,
) -> (Json, fsl_eval::simulation::StateKey) {
    let bounds = original_fixture_bounds(system);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let mut stream = system.initial_iter();
    for _ in 0..initial {
        let _ = stream.next_with(&mut ctx).expect("preceding genuine root");
    }
    let state = stream
        .next_with(&mut ctx)
        .expect("selected genuine root")
        .expect("root admitted");
    let expansion = system
        .successors(&state, &mut ctx)
        .expect("native expansion");
    let (transition, next) = expansion
        .successors
        .into_iter()
        .next()
        .expect("one enabled native step");
    let key = system
        .encoded_state_key(&next, system.identity_limits(), &ctx)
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
fn original_fixture_bounds(system: &ProtocolSystem<'_, Sc>) -> filament_exact::Bounds {
    let (owner, _) = system
        .model()
        .input()
        .reference_budget()
        .expect("original native owner");
    owner.lock().expect("original owner").bounds().clone()
}
fn read(raw: &Json) -> fsl_replay::ProtocolWireStep {
    fsl_replay::read_protocol_step(raw, "/steps/0").expect("shared raw-step reader")
}

#[trace("FR-895-AC-56", "FR-286-AC-41")]
#[test]
fn native_prefix_native_step_wire_bytes_are_pinned() {
    let world = world();
    let allowance = budget(VISITS, STORAGE);
    let cancel = allowance
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&allowance));
    let (raw, _) = raw_step(&system, 0);
    let step = read(&raw);
    let bytes = with_producer_native_protocol_prefix(
        &system,
        &allowance,
        0,
        &[step],
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
        |prefix| {
            let transition = prefix.transition(0).expect("matched native transition");
            let wire = fsl_replay::shared_wire::protocol_transition_wire(transition)
                .expect("the native transition has its existing wire spelling");
            filament_canonical::to_vec(&wire, filament_canonical::Limits::new(8_000_000))
                .expect("the native transition wire has canonical bytes")
        },
    )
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
    let original_budget = budget(VISITS, STORAGE);
    let cancel = original_budget
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&original_budget));
    for selected in 0..2 {
        with_producer_native_protocol_prefix(
            &system,
            &original_budget,
            selected,
            &[],
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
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
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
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
        with_producer_native_protocol_prefix(
            &system,
            &original_budget,
            2,
            &[],
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
            |_| ()
        ),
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
    let fixture = FixtureContext::new();
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let over = fsl_eval::simulation::protocol::over_reference(
        subject.model.simulation.clone(),
        "R",
        &subject.over,
        &mut ctx,
    )
    .expect("the bounded reference resolves")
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
    let mut replay = |document: &Json| {
        let wire = fsl_replay::read_protocol_counterexample(document).expect("valid shape");
        fsl_replay::replay_protocol_wire(&source, &trace_subject, &wire, &item, &mut ctx)
    };
    assert!(matches!(
        replay(&written)
            .expect("the terminal lasso replays")
            .settlement(),
        fsl_replay::ModelTraceObservation::Reproduced { .. }
    ));
    let allowance = budget(VISITS, STORAGE);
    let cancel = allowance
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&allowance));
    let native = |document: &Json| {
        let steps = document["prefix"]
            .as_array()
            .unwrap()
            .iter()
            .map(read)
            .collect::<Vec<_>>();
        [
            with_producer_native_protocol_prefix(
                &system,
                &allowance,
                0,
                &steps,
                &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
                |_| (),
            ),
            fsl_replay::with_native_protocol_prefix(
                &system,
                &allowance,
                0,
                &steps,
                &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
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
    let original_budget = budget(VISITS, STORAGE);
    let cancel = original_budget
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&original_budget));
    let (raw, _) = raw_step(&system, 0);
    let mut wrong_transition = raw.clone();
    wrong_transition["transition"] =
        serde_json::json!({"type":"protocol-transition", "step":"unreachable-step"});
    let mut wrong_record = raw.clone();
    wrong_record["send_record"] = Json::Null;
    let mut wrong_post = raw.clone();
    let bounds = original_fixture_bounds(&system);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let mut stream = system.initial_iter();
    stream
        .next_with(&mut ctx)
        .expect("first root")
        .expect("real root");
    let other = stream
        .next_with(&mut ctx)
        .expect("second root")
        .expect("real root");
    let key = system
        .encoded_state_key(&other, system.identity_limits(), &ctx)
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
            matches!(with_producer_native_protocol_prefix(&system, &original_budget, 0, &[read(&raw)], &mut crate::route::TestRoot::with_cancel(&cancel).exec(), |_| panic!("mismatch confers no prefix")), Err(NativeProtocolPrefixRefusal::Mismatch { step: 0, member: actual }) if actual == member)
        );
    }
}

#[trace("FR-895-AC-56", "FR-895-AC-57", "FR-895-AC-59")]
#[test]
fn native_prefix_requires_original_budget_identity_policy_and_cancel_handle() {
    let world = world();
    let original_budget = budget(VISITS, STORAGE);
    let cancel = original_budget
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&original_budget));
    let foreign = budget(VISITS, STORAGE);
    assert!(matches!(
        with_producer_native_protocol_prefix(
            &system,
            &foreign,
            0,
            &[],
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
            |_| ()
        ),
        Err(NativeProtocolPrefixRefusal::ForeignBudget)
    ));
    let mut foreign_ceiling = original_budget.clone();
    foreign_ceiling.1.input_bytes -= 1;
    assert!(matches!(
        with_producer_native_protocol_prefix(
            &system,
            &foreign_ceiling,
            0,
            &[],
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
            |_| ()
        ),
        Err(NativeProtocolPrefixRefusal::IdentityPolicy { .. })
    ));
    assert!(matches!(
        with_producer_native_protocol_prefix(
            &system,
            &original_budget,
            0,
            &[],
            &mut crate::route::TestRoot::new().exec(),
            |_| ()
        ),
        Err(NativeProtocolPrefixRefusal::ForeignCancellation)
    ));
    let absent = original(&world, None);
    assert!(matches!(
        with_producer_native_protocol_prefix(
            &absent,
            &original_budget,
            0,
            &[],
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
            |_| ()
        ),
        Err(NativeProtocolPrefixRefusal::MissingBudget)
    ));
    let different_system =
        original(&world, Some(&original_budget)).with_identity_limits(IdentityLimits {
            input_bytes: original_budget.1.input_bytes - 1,
        });
    assert!(matches!(
        with_producer_native_protocol_prefix(
            &different_system,
            &original_budget,
            0,
            &[],
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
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
    let bounds = original_budget
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .clone();
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let model = ModelSystem::new(subject.model.simulation.clone(), &mut ctx)
        .expect("actual selected model");
    let selected_tso = ProtocolSystem::new(model, &subject, Tso::default(), &mut ctx)
        .expect("actual selected Tso owner")
        .with_identity_limits(original_budget.1);
    assert!(matches!(
        with_producer_native_protocol_prefix(
            &selected_tso,
            &original_budget,
            0,
            &[],
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
            |_| panic!("unsupported owner must not execute as Sc")
        ),
        Err(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Unsupported(_)
        ))
    ));
}

#[trace("FR-895-AC-57")]
#[test]
fn native_prefix_preserves_requested_and_deadline_causes() {
    let world = world();
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let original_budget = budget(VISITS, STORAGE);
        let cancel = original_budget
            .0
            .lock()
            .expect("original owner")
            .bounds()
            .cancel()
            .clone();
        let system = original(&world, Some(&original_budget));
        let fixture = FixtureContext::new().with_cancel(cancel.clone());
        let fixture = if cause == CancelCause::Deadline {
            fixture.with_deadline()
        } else {
            cancel.cancel(CancelCause::Requested);
            fixture
        };
        let mut ctx = fsl_replay_spine::route::route_ctx(fixture.bounds(), crate::route::storage());
        assert!(
            matches!(with_producer_native_protocol_prefix(&system, &original_budget, 0, &[], &mut ctx, |_| panic!("cancelled prefix unavailable")), Err(NativeProtocolPrefixRefusal::Stopped { stop: filament_exact::Stop::Cancelled { cause: actual }, .. }) if actual == cause)
        );
    }
}

#[trace("FR-895-AC-57")]
#[test]
fn native_prefix_drops_ledger_guards_before_callback() {
    let world = world();
    let original_budget = budget(VISITS, STORAGE);
    let cancel = original_budget
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&original_budget));
    with_producer_native_protocol_prefix(
        &system,
        &original_budget,
        0,
        &[],
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
        |prefix| {
            assert!(prefix.checkpoint(0).is_some());
            let _guard = original_budget
                .0
                .try_lock()
                .expect("prefix callback reacquires actual ledger");
        },
    )
    .expect("short original-ledger guards");
}

#[trace("FR-895-AC-57")]
#[test]
fn native_prefix_respects_live_storage_of_original_route() {
    let world = world();
    let fixture = FixtureContext::new();
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let storage = ctx.builder().clone();
    let allowance = (
        Arc::new(Mutex::new(
            NativeJoinBudget::new(u64::MAX, storage.bound()).with_execution(ctx.bounds(), &storage),
        )),
        IdentityLimits {
            input_bytes: 8_000_000,
        },
    );
    let mut subject = world.subject();
    subject.model.simulation.input = subject
        .model
        .simulation
        .input
        .clone()
        .with_reference_budget(Arc::clone(&allowance.0), allowance.1);
    let model =
        ModelSystem::new(subject.model.simulation.clone(), &mut ctx).expect("real fixture model");
    let system = ProtocolSystem::new(model, &subject, Sc, &mut ctx)
        .expect("real fixture protocol")
        .with_identity_limits(allowance.1);
    let held = storage
        .reserve(storage.bound() - storage.live())
        .expect("reserve the remaining live bytes");
    let result =
        with_producer_native_protocol_prefix(&system, &allowance, 0, &[], &mut ctx, |_| {
            panic!("prefix cannot be retained within the original route's storage")
        });
    assert!(matches!(
        result,
        Err(NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::WorkspaceLimit { .. }
            ),
            ..
        })
    ));
    drop(held);
    with_producer_native_protocol_prefix(&system, &allowance, 0, &[], &mut ctx, |prefix| {
        assert!(prefix.checkpoint(0).is_some());
    })
    .expect("dropping the lease reclaims the route's storage");
}

#[trace("FR-895-AC-57")]
#[test]
fn native_prefix_original_poison_is_a_typed_stop() {
    let world = world();
    let allowance = budget(VISITS, STORAGE);
    let cancel = allowance
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&allowance));
    let handle = Arc::clone(&allowance.0);
    assert!(std::thread::spawn(move || {
        let _guard = handle.lock().expect("actual original ledger");
        panic!("poison original ledger");
    })
    .join()
    .is_err());
    cancel.cancel(CancelCause::Requested);
    assert!(matches!(
        with_producer_native_protocol_prefix(
            &system,
            &allowance,
            0,
            &[],
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
            |_| panic!("poisoned prefix unavailable")
        ),
        Err(NativeProtocolPrefixRefusal::Poisoned)
    ));
}

#[trace("FR-895-AC-57")]
#[test]
fn native_prefix_stopped_route_preserves_cause() {
    let world = world();
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let allowance = budget(VISITS, STORAGE);
        let cancel = allowance
            .0
            .lock()
            .expect("original owner")
            .bounds()
            .cancel()
            .clone();
        let system = original(&world, Some(&allowance));
        let fixture = FixtureContext::new().with_cancel(cancel.clone());
        let fixture = if cause == CancelCause::Deadline {
            fixture.with_deadline()
        } else {
            cancel.cancel(CancelCause::Requested);
            fixture
        };
        let mut ctx = fsl_replay_spine::route::route_ctx(fixture.bounds(), crate::route::storage());
        let refusal =
            with_producer_native_protocol_prefix(&system, &allowance, 0, &[], &mut ctx, |_| {
                panic!("cancelled route confers no prefix")
            })
            .expect_err("the stopped route cannot expose the prefix");
        assert_eq!(refusal.cancellation(), Some(cause));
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
            &mut crate::route::TestRoot::with_cancel(cancel).exec(),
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
    let source_budget = budget(VISITS, STORAGE);
    let cancel = source_budget
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let source = original(&world, Some(&source_budget));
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
    let package_budget = budget(VISITS, STORAGE);
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, STORAGE);
    *package_budget.0.lock().expect("original package owner") =
        NativeJoinBudget::new(VISITS, STORAGE).with_execution(fixture.bounds(), &storage);
    let (identities, equality) = {
        let package_budget = package_budget.0.lock().expect("original package ledger");
        (
            fsl_package::identity_rows(
                &emission,
                admitted.admitted(),
                package_budget.bounds(),
                package_budget.storage(),
            )
            .expect("authentic identity rows"),
            fsl_package::equality_witness(
                &emission,
                admitted.admitted(),
                package_budget.bounds(),
                package_budget.storage(),
            )
            .expect("authentic equality witness"),
        )
    };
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
        &mut package_budget.0.lock().expect("original package ledger"),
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
    let bounds = package_budget
        .0
        .lock()
        .expect("original package owner")
        .bounds()
        .clone();
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let model =
        ModelSystem::new(native.model.simulation.clone(), &mut ctx).expect("actual package model");
    let package = ProtocolSystem::new_package(model, &native, Sc, &mut ctx)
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
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("original admitted package key fits bounds")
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
    let bounds = original_fixture_bounds(system);
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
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
                    let key = system.encoded_state_key(&reached[*next].state, system.identity_limits(), &ctx).expect("original full key");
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
    let allowance = budget(VISITS, STORAGE);
    let system = original(&world, Some(&allowance));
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
    let allowance = budget(VISITS, STORAGE);
    let cancel = allowance
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&allowance));
    let (raw, origin) = raw_path_to_business_effect(&system);
    let steps = raw.iter().map(read).collect::<Vec<_>>();
    with_producer_native_protocol_prefix(&system, &allowance, 0, &steps, &mut crate::route::TestRoot::with_cancel(&cancel).exec(), |prefix| {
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
    for stop in 1..4 {
        let allowance = budget(VISITS, STORAGE);
        let cancel = allowance
            .0
            .lock()
            .expect("original owner")
            .bounds()
            .cancel()
            .clone();
        let system = original(&world, Some(&allowance));
        let (raw, origin) = raw_path_to_business_effect(&system);
        let steps = raw.iter().map(read).collect::<Vec<_>>();
        let bounds = allowance.0.lock().expect("original owner").bounds().clone();
        let mut ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let storage = ctx.builder().clone();
        let result = with_producer_native_protocol_prefix(
            &system,
            &allowance,
            0,
            &steps,
            &mut ctx,
            |prefix| {
                let _held = if stop == 1 {
                    Some(
                        storage
                            .reserve(storage.bound() - storage.live())
                            .expect("reserve remaining original callback storage"),
                    )
                } else {
                    cancel.cancel(if stop == 2 {
                        CancelCause::Requested
                    } else {
                        CancelCause::Deadline
                    });
                    None
                };
                let path = serde_json::json!({"type":"thread-path", "instance":origin.to_string(), "steps":[]});
                let inner = prefix.business_effect_path_matches(prefix.len() - 1, &path);
                assert!(inner.is_err(), "comparison keeps the original stop");
                // The caller cannot hide the same scope's latched refusal by
                // returning success after ignoring the comparison Result.
            },
        );
        match stop {
            1 => assert!(matches!(
                result,
                Err(NativeProtocolPrefixRefusal::Stopped {
                    stop: filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::WorkspaceLimit { .. }
                    ),
                    ..
                })
            )),
            2 => assert!(matches!(
                result,
                Err(NativeProtocolPrefixRefusal::Stopped {
                    stop: filament_exact::Stop::Cancelled {
                        cause: CancelCause::Requested
                    },
                    ..
                })
            )),
            _ => assert!(matches!(
                result,
                Err(NativeProtocolPrefixRefusal::Stopped {
                    stop: filament_exact::Stop::Cancelled {
                        cause: CancelCause::Deadline
                    },
                    ..
                })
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
    let allowance = budget(VISITS, STORAGE);
    let cancel = allowance
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&allowance));
    let (raw, origin) = raw_path_to_business_effect(&system);
    let steps = raw.iter().map(read).collect::<Vec<_>>();
    with_producer_native_protocol_prefix(&system, &allowance, 0, &steps, &mut crate::route::TestRoot::with_cancel(&cancel).exec(), |prefix| {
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
fn native_prefix_codec_checks_original_owner_before_work() {
    let world = world();
    let allowance = budget(VISITS, STORAGE);
    let system = original(&world, Some(&allowance));
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(7),
        form: "recording-raw-prefix",
    };
    let bounds = allowance.0.lock().expect("original owner").bounds().clone();
    admit_native_protocol_work(&system, &allowance, &bounds, locus)
        .expect("the original owner admits the codec");
    let fresh = budget(VISITS, STORAGE);
    assert_eq!(
        admit_native_protocol_work(&system, &fresh, &bounds, locus),
        Err(NativeProtocolPrefixRefusal::ForeignBudget)
    );
}

#[test]
#[trace("FR-895-AC-56", "FR-895-AC-57")]
fn native_prefix_codec_same_scope_admission_latches_cancel_before_capacity() {
    let world = world();
    let allowance = budget(VISITS, STORAGE);
    let cancel = allowance
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&allowance));
    let result = with_producer_native_protocol_prefix(
        &system,
        &allowance,
        0,
        &[],
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
        |prefix| {
            let mut list = Vec::<u64>::new();
            cancel.cancel(CancelCause::Requested);
            assert!(matches!(
                prefix.reserve_items(&mut list, 1),
                Err(NativeProtocolPrefixRefusal::Stopped {
                    stop: filament_exact::Stop::Cancelled {
                        cause: CancelCause::Requested
                    },
                    ..
                })
            ));
            assert_eq!(list.capacity(), 0, "no allocation after original stop");
            assert!(matches!(
                prefix.admit_owned_storage(1),
                Err(NativeProtocolPrefixRefusal::Stopped {
                    stop: filament_exact::Stop::Cancelled {
                        cause: CancelCause::Requested
                    },
                    ..
                })
            ));
        },
    );
    assert!(
        matches!(
            result,
            Err(NativeProtocolPrefixRefusal::Stopped {
                stop: filament_exact::Stop::Cancelled {
                    cause: CancelCause::Requested
                },
                ..
            })
        ),
        "ignored callback refusal remains latched"
    );
}

#[test]
#[trace("FR-217-AC-11", "FR-895-AC-56", "FR-895-AC-57")]
fn native_prefix_reader_owned_step_preserves_original_shape_key_and_payload_ownership() {
    let world = world();
    let allowance = budget(VISITS, STORAGE);
    let cancel = allowance
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&allowance));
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
        &crate::route::TestRoot::with_cancel(&cancel).exec(),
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
}

#[test]
#[trace("FR-217-AC-11", "FR-895-AC-56", "FR-895-AC-57")]
fn native_prefix_reader_malformed_parity_and_storage_before_diagnostic() {
    let world = world();
    let allowance = budget(VISITS, STORAGE);
    let system = original(&world, Some(&allowance));
    let bounds = allowance.0.lock().expect("original owner").bounds().clone();
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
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
                &ctx,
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
                &ctx,
                escaped,
                base.into(),
                locus
            )
            .expect_err("same admitted raw-token spelling"),
            NativeProtocolPrefixRefusal::StepWire(expected)
        );
    }
    let no_storage = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits {
            builder_bytes: 0,
            ..filament_eval::StorageLimits::default()
        },
    );
    let mut unknown = valid;
    let name = "x".repeat(4096);
    unknown[name.clone()] = Json::Null;
    let denied = fsl_replay::read_native_protocol_step_owned(
        &system,
        &allowance,
        &no_storage,
        unknown,
        "/p/3".into(),
        locus,
    )
    .expect_err("diagnostic bytes must be admitted before formatting");
    assert!(matches!(denied, NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit {
                bound: 0,
                requested: filament_exact::Needed::Exact(needed),
                ..
            }),
            locus: Some(actual),
        } if needed == ("/p/3".len() + 1 + name.len()) as u64 && actual == locus));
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
    let allowance = budget(VISITS, STORAGE);
    let cancel = allowance
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&allowance));
    let bounds = allowance.0.lock().expect("original owner").bounds().clone();
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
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
        fsl_replay::read_native_protocol_node_key(&system, &allowance, &ctx, &text, locus)
            .expect("original budgeted node text owner"),
        *expected
    );
    assert!(matches!(
        fsl_replay::read_native_protocol_node_key(&system, &allowance, &ctx, "{}", locus),
        Err(NativeProtocolPrefixRefusal::Fault(_))
    ));
    let output = fsl_replay::project_native_protocol_output(
        &system,
        &allowance,
        &ctx,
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
    let short = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits {
            builder_bytes: 0,
            ..filament_eval::StorageLimits::default()
        },
    );
    let denied =
        fsl_replay::read_native_protocol_node_key(&system, &allowance, &short, &text, locus)
            .expect_err("original live storage before parser");
    assert!(matches!(denied, NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { .. }),
            locus: Some(actual),
        } if actual == locus));
    assert!(matches!(
        fsl_replay::project_native_protocol_output(
            &system,
            &allowance,
            &short,
            &Plain {
                label: "bounded",
                count: 0,
                ready: false
            },
            locus
        ),
        Err(NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { .. }),
            locus: Some(actual),
        }) if actual == locus
    ));
    let _deadline = FixtureContext::new()
        .with_cancel(cancel.clone())
        .with_deadline();
    assert!(matches!(
        fsl_replay::read_native_protocol_node_key(&system, &allowance, &ctx, &text, locus),
        Err(NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::Cancelled {
                cause: CancelCause::Deadline
            },
            ..
        })
    ));
}

#[test]
#[trace("FR-895-AC-54", "FR-895-AC-55", "FR-895-AC-57", "FR-895-AC-58")]
fn native_prefix_json_payload_ownership_preserves_original_ledger_and_token() {
    let world = world();
    let allowance = budget(VISITS, STORAGE);
    let cancel = allowance
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&allowance));
    let payload: Json = serde_json::from_str(r#"{"record":[123456789012345678901234567890,"actual retained field"],"clock":{"seen":true}}"#).expect("original owned JSON fields");
    let original_text = payload["record"][1]
        .as_str()
        .expect("owned string")
        .as_ptr();
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(8),
        form: "recording-retained-json",
    };
    let root = crate::route::TestRoot::with_cancel(&cancel);
    let ctx = root.exec();
    admit_native_protocol_json_ownership(&system, &allowance, &ctx, &payload, locus)
        .expect("original pre-prefix logical payload ownership");
    admit_recording_read_work(&allowance, &cancel, locus)
        .expect("resource-only contextual read requires no reconstructed system");
    with_producer_native_protocol_prefix(
        &system,
        &allowance,
        0,
        &[],
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
        |prefix| {
            prefix
                .admit_json_ownership(&payload)
                .expect("same callback scope, no new ledger");
            assert_eq!(
                payload["record"][1]
                    .as_str()
                    .expect("still owned by input")
                    .as_ptr(),
                original_text,
                "metadata admission neither moves nor clones JSON"
            );
        },
    )
    .expect("authentic callback owner");
    let bounds = allowance.0.lock().expect("original owner").bounds().clone();
    let short = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits {
            builder_bytes: 0,
            ..filament_eval::StorageLimits::default()
        },
    );
    let denied = admit_native_protocol_json_ownership(&system, &allowance, &short, &payload, locus)
        .expect_err("original live storage bounds payload inspection and transfer");
    assert!(matches!(
        denied,
        NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { .. }),
            locus: Some(actual),
        } if actual == locus
    ));
    let foreign = budget(VISITS, STORAGE);
    assert_eq!(
        admit_native_protocol_json_ownership(&system, &foreign, &ctx, &payload, locus),
        Err(NativeProtocolPrefixRefusal::ForeignBudget)
    );
    let deadline = FixtureContext::new()
        .with_cancel(cancel.clone())
        .with_deadline();
    assert!(matches!(
        admit_recording_read_work(&allowance, deadline.bounds().cancel(), locus),
        Err(NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::Cancelled {
                cause: CancelCause::Deadline
            },
            ..
        })
    ));
    assert!(matches!(
        admit_native_protocol_json_ownership(&system, &allowance, &ctx, &payload, locus),
        Err(NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::Cancelled {
                cause: CancelCause::Deadline
            },
            ..
        })
    ));
}

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-58")]
fn native_prefix_recording_read_clone_preserves_owned_numeric_families_and_controls() {
    let allowance = budget(VISITS, STORAGE);
    let cancel = allowance
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    // This is an already-owned immutable input. Its numbers were constructed
    // by the original input owner, before resource-only materialization.
    let original: Json = serde_json::from_str(r#"{"numbers":[0,-1,18446744073709551615,-9223372036854775808,123456789012345678901234567890.125e+99,1.2300e-99999,-0,1E+009],"plain":"original owned result"}"#).expect("actual owned numeric families");
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(6),
        form: "recording-read-result",
    };
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let fresh = fsl_replay::clone_recording_read_json(&allowance, &ctx, &original, locus)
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
    let short = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits {
            builder_bytes: 0,
            ..filament_eval::StorageLimits::default()
        },
    );
    let denied = fsl_replay::clone_recording_read_json(&allowance, &short, &original, locus)
        .expect_err("original live storage bound before materialization");
    assert!(matches!(
        denied,
        NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { .. }),
            locus: Some(actual),
        } if actual == locus
    ));
    let _deadline = FixtureContext::new()
        .with_cancel(cancel.clone())
        .with_deadline();
    assert!(matches!(
        fsl_replay::clone_recording_read_json(&allowance, &ctx, &original, locus),
        Err(NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::Cancelled {
                cause: CancelCause::Deadline
            },
            ..
        })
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
    let allowance = budget(VISITS, STORAGE);
    let cancel = allowance
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&allowance));
    let (raw, _) = raw_path_to_business_effect(&system);
    let steps = raw.iter().map(read).collect::<Vec<_>>();
    with_producer_native_protocol_prefix(
        &system,
        &allowance,
        0,
        &steps,
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
        |prefix| {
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
            let two = filament_exact::Value::Integer(fixture_integer_value(i128::from(2_i64)));
            let three = filament_exact::Value::Integer(fixture_integer_value(i128::from(3_i64)));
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
        },
    )
    .expect("original typed bridge");
}

#[test]
#[trace("FR-895-AC-56", "FR-895-AC-57")]
fn native_prefix_supplied_value_reference_resolves_authentic_members_and_rejects_spoofs() {
    let world = world();
    let allowance = budget(VISITS, STORAGE);
    let cancel = allowance
        .0
        .lock()
        .expect("original owner")
        .bounds()
        .cancel()
        .clone();
    let system = original(&world, Some(&allowance));
    let model = system.model();
    let declared = model
        .type_identity(&crate::fill::key("Cell"))
        .expect("original Cell");
    let unrelated = model
        .type_identity(&crate::fill::key("Idle"))
        .expect("original unrelated Idle universe");
    let bounds = original_fixture_bounds(&system);
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let expected = model
        .object_reference(&crate::fill::key("Cell"), "c", &ctx)
        .expect("original authored member oracle");
    with_producer_native_protocol_prefix(
        &system,
        &allowance,
        0,
        &[],
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
        |prefix| {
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
                    fsl_semantics::model::key::PopulationKey::decode(
                        "ix://foreign/cells".to_owned(),
                    ),
                    "c",
                    &declared,
                ),
                (
                    fsl_semantics::model::key::PopulationKey::decode(
                        "ix://test/fill/cells".to_owned(),
                    ),
                    "foreign",
                    &declared,
                ),
                (
                    fsl_semantics::model::key::PopulationKey::decode(
                        "ix://test/fill/cells".to_owned(),
                    ),
                    "c",
                    &unrelated,
                ),
                (
                    fsl_semantics::model::key::PopulationKey::decode(
                        "ix://test/fill/idles".to_owned(),
                    ),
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
        },
    )
    .expect("authentic model resolver");
}

#[test]
#[trace("FR-895-AC-56", "FR-895-AC-57", "FR-895-AC-58")]
fn native_prefix_supplied_value_bridge_keeps_original_storage_and_cancel() {
    let world = world();
    for reference in [false, true] {
        for stop in 1..4 {
            let allowance = budget(VISITS, STORAGE);
            let cancel = allowance
                .0
                .lock()
                .expect("original owner")
                .bounds()
                .cancel()
                .clone();
            let system = original(&world, Some(&allowance));
            let declared = system
                .model()
                .reference_model()
                .type_identity(&crate::fill::key("Cell"))
                .expect("original type");
            let bounds = allowance.0.lock().expect("original owner").bounds().clone();
            let mut ctx = fsl_replay_spine::route::route_ctx(
                &bounds,
                filament_eval::StorageLimits::default(),
            );
            let storage = ctx.builder().clone();
            let result = with_producer_native_protocol_prefix(
                &system,
                &allowance,
                0,
                &[],
                &mut ctx,
                |prefix| {
                    let _held = if stop == 1 {
                        Some(
                            storage
                                .reserve(storage.bound() - storage.live())
                                .expect("reserve remaining original callback storage"),
                        )
                    } else {
                        cancel.cancel(if stop == 2 {
                            CancelCause::Requested
                        } else {
                            CancelCause::Deadline
                        });
                        None
                    };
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
                1 => assert!(matches!(
                    result,
                    Err(NativeProtocolPrefixRefusal::Stopped {
                        stop: filament_exact::Stop::Physical(
                            filament_exact::PhysicalStop::WorkspaceLimit { .. }
                        ),
                        ..
                    })
                )),
                2 => assert!(matches!(
                    result,
                    Err(NativeProtocolPrefixRefusal::Stopped {
                        stop: filament_exact::Stop::Cancelled {
                            cause: CancelCause::Requested
                        },
                        ..
                    })
                )),
                _ => assert!(matches!(
                    result,
                    Err(NativeProtocolPrefixRefusal::Stopped {
                        stop: filament_exact::Stop::Cancelled {
                            cause: CancelCause::Deadline
                        },
                        ..
                    })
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
    let allowance = budget(VISITS, STORAGE);
    let bounds = allowance.0.lock().expect("original owner").bounds().clone();
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let actual = fsl_replay::materialize_recording_read_json(
        &allowance, &ctx, text, 8_000_000, &original, locus,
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
        &ctx,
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
        &ctx,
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
        &ctx,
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
        &allowance, &ctx, canonical, 8_000_000, &original, locus,
    )
    .expect("a canonical spelling of the original number is accepted");
    assert_eq!(
        restored["rows"][1]["value"].as_number().unwrap().as_str(),
        "1.50"
    );
    let changed = br#"{"rows":[{"value":9007199254740993},{"value":1.25}]}"#;
    assert!(
        matches!(fsl_replay::materialize_recording_read_json(&allowance,&ctx,changed,8_000_000,&original,locus),Err(NativeProtocolPrefixRefusal::NumberHintMismatch { pointer }) if pointer == "/rows/1/value")
    );
    let short = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits {
            builder_bytes: 0,
            ..filament_eval::StorageLimits::default()
        },
    );
    let error = fsl_replay::materialize_recording_read_json(
        &allowance, &short, text, 8_000_000, &original, locus,
    )
    .expect_err("original live storage bound prevents materialization");
    assert!(matches!(
        error,
        NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::WorkspaceLimit { .. }
            ),
            ..
        }
    ));
    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    let poisoned = budget(VISITS, STORAGE);
    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _guard = poisoned.0.lock().unwrap();
        panic!("actual original ledger poison");
    }));
    assert_eq!(
        fsl_replay::materialize_recording_read_json(
            &poisoned,
            &crate::route::TestRoot::with_cancel(&cancelled).exec(),
            b"malformed",
            8_000_000,
            &original,
            locus
        ),
        Err(NativeProtocolPrefixRefusal::Poisoned)
    );
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let fresh = budget(VISITS, STORAGE);
        let token = fresh
            .0
            .lock()
            .expect("original owner")
            .bounds()
            .cancel()
            .clone();
        let fixture = FixtureContext::new().with_cancel(token.clone());
        let fixture = if cause == CancelCause::Deadline {
            fixture.with_deadline()
        } else {
            token.cancel(CancelCause::Requested);
            fixture
        };
        let ctx = fsl_replay_spine::route::route_ctx(fixture.bounds(), crate::route::storage());
        assert!(
            matches!(fsl_replay::materialize_recording_read_json(&fresh,&ctx,text,8_000_000,&original,locus),Err(NativeProtocolPrefixRefusal::Stopped { stop: filament_exact::Stop::Cancelled { cause: actual }, .. }) if actual==cause)
        );
    }
}

#[test]
#[trace("FR-895-AC-56", "FR-895-AC-57", "FR-895-AC-58")]
fn native_prefix_node_text_source_package_roundtrip_and_live_storage() {
    with_source_and_genuine_package_native(
        |source, source_budget, package, package_budget, _, world, package_key| {
            let source_key = world
                .package
                .checked()
                .protocol_node_keys("R")
                .expect("original checked control keys")
                .nodes()
                .values()
                .find(|key| *key == package_key)
                .expect("genuine emitted package control retains its original source key");
            let expected =
                serde_json::to_string(&fsl_foundation::node_wire::WireNodeId(source_key.clone()))
                    .expect("existing shared node wire fixture outside new owner boundary");
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(9),
                form: "original-deciding-element-node-text",
            };
            let cases = [
                (source, source_budget, source_key),
                (package, package_budget, package_key),
            ];
            for (system, allowance, key) in cases {
                let bounds = allowance.0.lock().expect("original owner").bounds().clone();
                let ctx = fsl_replay_spine::route::route_ctx(
                    &bounds,
                    filament_eval::StorageLimits::default(),
                );
                let actual = fsl_replay::project_native_protocol_node_text(
                    system, allowance, &ctx, key, locus,
                )
                .expect("funded original node text");
                assert_eq!(actual, expected);
                assert_eq!(
                    fsl_replay::read_native_protocol_node_key(
                        system, allowance, &ctx, &actual, locus
                    )
                    .expect("original sibling node reader roundtrip"),
                    *key
                );
                let storage = ctx.builder();
                let held = storage
                    .reserve(storage.bound() - storage.live())
                    .expect("reserve remaining live bytes");
                let failure = fsl_replay::project_native_protocol_node_text(
                    system, allowance, &ctx, key, locus,
                )
                .expect_err("the codec cannot build a node while the original storage is full");
                assert!(matches!(failure, NativeProtocolPrefixRefusal::Stopped {
                            stop: filament_exact::Stop::Physical(
                                filament_exact::PhysicalStop::WorkspaceLimit { .. }
                            ),
                            locus: Some(actual),
                        } if actual == locus));
                drop(held);
                assert_eq!(
                    fsl_replay::project_native_protocol_node_text(
                        system, allowance, &ctx, key, locus,
                    )
                    .expect("the codec resumes after storage is released"),
                    actual,
                );
            }
        },
    );
}

#[test]
#[trace("FR-896-AC-12", "FR-895-AC-58")]
fn recording_root_witness_codec_preserves_actual_source_package_caller_root() {
    use fsl_replay::protocol_analysis::AssessedRootDraft;
    with_source_and_genuine_package_native(
        |source, source_budget, package, package_budget, _, world, key| {
            let source_bounds = source_budget
                .0
                .lock()
                .expect("source owner")
                .bounds()
                .clone();
            let source_ctx = fsl_replay_spine::route::route_ctx(
                &source_bounds,
                filament_eval::StorageLimits::default(),
            );
            let reference = source
                .model()
                .object_reference(&crate::fill::key("Cell"), "c", &source_ctx)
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
            let fixture = FixtureContext::new();
            let wire_limits =
                fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage());
            for (system, allowance) in [(source, source_budget), (package, package_budget)] {
                let bounds = allowance.0.lock().expect("original owner").bounds().clone();
                let ctx = fsl_replay_spine::route::route_ctx(
                    &bounds,
                    filament_eval::StorageLimits::default(),
                );
                let locus = NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(11),
                    form: "recording-caller-root-witness",
                };
                assert!(native_protocol_recording_root_matches(
                    system, allowance, &ctx, &reference, locus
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
                                    projected_nodes:
                                        fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                                },
                            )),
                            &wire_limits,
                        )
                        .expect("the admitted runtime path serializes")
                    };
                    for position in [Some(1), None] {
                        // Optional position is a representation check; eligibility
                        // for closed absence belongs to the native assessment.
                        let (owned, _root_storage) =
                            fsl_replay::protocol_analysis::copy_assessed_root_funded(
                                &draft, system, allowance, &bounds, locus,
                            )
                            .unwrap();
                        let deciding = fsl_replay::project_native_protocol_node_text(
                            system, allowance, &ctx, key, locus,
                        )
                        .expect("the checked deciding node has native wire text");
                        // This fixture exercises the public representation codec
                        // for both optional-position forms.
                        let record = fsl_replay::SeparatingWitnessRecord {
                            quantifier: None,
                            deciding_comparison: None,
                            operands: None,
                            decision_path: None,
                            deciding_element: fsl_replay::DecidingElement::Protocol(deciding),
                            index: None,
                            value_path: fsl_replay::RuntimeValuePath {
                                observation: owned.observation.expect("copied observation"),
                                subject: fsl_replay::ValuePathSubject::Object(
                                    owned.object.expect("copied object"),
                                ),
                                steps: Vec::new(),
                            },
                            trace_position: position.map(|position: u64| {
                                fsl_replay::TracePosition::new(position.to_string())
                            }),
                        };
                        let wire = record
                            .recording_wire_funded(system, allowance, &ctx, locus)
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
                                projected_nodes:
                                    fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                            },
                        );
                        assert!(fixture_path_equal(
                            &record.value_path,
                            &expected_path,
                            &mut path_owner,
                        ));
                        assert!(record.value_path.steps.is_empty());
                        assert!(expected_path.steps.is_empty());
                        assert!(matches!(
                            &record.deciding_element,
                            fsl_replay::DecidingElement::Protocol(node) if node == &expected_node
                        ));
                    }
                }
            }
        },
    );
}

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-58")]
fn recording_root_witness_codec_respects_original_live_storage() {
    use fsl_replay::protocol_analysis::AssessedRootDraft;
    with_source_and_genuine_package_native(
        |source, source_budget, package, package_budget, _, world, _| {
            let source_bounds = source_budget
                .0
                .lock()
                .expect("source owner")
                .bounds()
                .clone();
            let source_ctx = fsl_replay_spine::route::route_ctx(
                &source_bounds,
                filament_eval::StorageLimits::default(),
            );
            let reference = source
                .model()
                .object_reference(&crate::fill::key("Cell"), "c", &source_ctx)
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
            for (system, allowance) in cases {
                let (bounds, storage) = {
                    let owner = allowance.0.lock().expect("original native owner");
                    (owner.bounds().clone(), owner.storage().clone())
                };
                let held = storage
                    .reserve(storage.bound() - storage.live())
                    .expect("reserve remaining live bytes");
                let error = fsl_replay::protocol_analysis::copy_assessed_root_funded(
                    &draft, system, allowance, &bounds, locus,
                )
                .unwrap_err();
                assert!(matches!(error, NativeProtocolPrefixRefusal::Stopped {
                            stop: filament_exact::Stop::Physical(
                                filament_exact::PhysicalStop::WorkspaceLimit { .. }
                            ),
                            locus: Some(actual),
                        } if actual == locus));
                drop(held);
                let (copied, _lease) = fsl_replay::protocol_analysis::copy_assessed_root_funded(
                    &draft, system, allowance, &bounds, locus,
                )
                .expect("live storage is available after releasing the original lease");
                assert_eq!(copied.observation, draft.observation);
                assert_eq!(copied.object, draft.object);
            }
        },
    );
}
