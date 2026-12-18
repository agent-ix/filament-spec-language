// SPDX-License-Identifier: AGPL-3.0-or-later
//! A refinement whose step rows select a concrete protocol (FR-136): S3
//! checks it and FR-148 decides a model refinement against an abstract
//! protocol subject, with protocol-state replay inputs kept explicit.

mod concrete_rows;
mod concrete_scheduler;
mod false_claim;

use crate::refinement_protocol_support::cas_twice;
use filament_exact::Cancel;
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
use fsl_analyze::model_check::{check_refinement, ModelCheckRefusal, RefinementCheckRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::operation_identity_text;
use fsl_eval::simulation::protocol::StepKind;
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::refinement::{check_protocol_initial, check_protocol_step, open_protocol_systems};
use fsl_replay::{
    check_simulation_certificate, replay_protocol_assumption_witness, replay_refinement_trace,
    settle_refinement_safety, settle_refinement_safety_with_assumption_replay, Certification,
    ClosureRefusal, ConcreteStep, ModelCheckLimits, ProofBasis, ProtocolAssumptionReplaySettlement,
    RefinementPosition, RefinementTraceSettlement, SafetyOutcome, SettlementBasis,
    SimulationCertificateRequest, SimulationRefusal, StepVerdict, Taken, TerminalValue,
};
use ix_trace_rs::trace;

use crate::refinement_fixture::{cas_refines_counter, World, UNLIMITED};
use crate::refinement_fixture::{failing_compensation, key, Variant, CAS, SPEC};
use crate::ring_world::{
    key as ring_key, RingWorld, Variant as RingVariant, QUEUE as RING_QUEUE, RING as RING_MODEL,
    UNLIMITED as RING_UNLIMITED,
};

fn output_admission() -> fsl_foundation::budget::OutputAdmission {
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    crate::analyze_cli_support::output_admission_for_limits(&limits)
}

fn copied_assumption_safety(outcome: &SafetyOutcome) -> SafetyOutcome {
    let SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(witness),
        stats,
    } = outcome
    else {
        panic!("expected a protocol-assumption undecided outcome: {outcome:?}");
    };
    SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(Box::new(
            (**witness).clone(),
        )),
        stats: *stats,
    }
}

fn cas_once() -> String {
    cas_twice(false, false)
        .replace("protocol Twice", "protocol Once")
        .replace("abstract Spec::Twice", "abstract Spec::Once")
        .replace("refinement CasTwice", "refinement CasOnce")
        .replace(
            "attempt a2 by w on Spec::Counter::inc contracts [] as (r2: Spec::Counter) { true };",
            "",
        )
}

fn protocol_binding(world: &World) -> fsl_replay::ProtocolBindingData {
    selected_binding(
        world.package(),
        &world.refinement(),
        fsl_eval::model_subject::ModelInstance {
            population: key(SPEC, "counters"),
            key: "c".to_owned(),
        },
    )
}

fn selected_binding(
    package: &fsl_package::CheckedPackage,
    refinement: &dyn fsl_replay::RefinementRead,
    over: fsl_eval::model_subject::ModelInstance,
) -> fsl_replay::ProtocolBindingData {
    let fsl_semantics::check::AbstractSide::Protocol { clause, .. } = refinement.abstract_side()
    else {
        panic!("expected a protocol")
    };
    let protocol = package
        .checked()
        .protocol(clause)
        .expect("the selected protocol");
    let roles = protocol
        .roles()
        .iter()
        .filter(|role| !role.replicated())
        .map(|role| fsl_eval::model_subject::RoleBinding {
            role: role.name().to_owned(),
            model: role
                .model_selection()
                .or_else(|| {
                    role.context()
                        .as_ref()
                        .map(|context| context.original().package())
                })
                .expect("role model")
                .to_owned(),
        })
        .collect();
    fsl_replay::ProtocolBindingData {
        protocol: clause.clone(),
        roles,
        memory: fsl_eval::simulation::protocol::ResolvedMemory::resolve(protocol, &[])
            .expect("default memory"),
        over,
        capacities: Vec::new(),
    }
}

/// Native bindings for the checked owner of a protocol refinement.
fn native_replay_request<'p, 'r>(
    concrete: fsl_eval::simulation::model::ModelSimulationRequest<'p>,
    refinement: &str,
    abstract_initial: Vec<fsl_semantics::model::observation::DocumentRef>,
    binding: fsl_replay::ProtocolBindingData,
    cancel: &'r Cancel,
) -> fsl_replay::RefinementReplayRequest<'p, 'r> {
    fsl_replay::RefinementReplayRequest {
        cancel,
        subject: SimulationCertificateRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: Some(binding),
            concrete: fsl_replay::checked_subject(&concrete, Vec::new())
                .expect("the native concrete subject"),
            refinement: refinement.to_owned(),
            abstract_initial: abstract_initial.into(),
        },

        limits: ModelCheckLimits::default(),
        retained: None,
    }
}

fn replay_request<'p, 'r>(
    world: &'p World,
    cancel: &'r Cancel,
) -> fsl_replay::RefinementReplayRequest<'p, 'r> {
    native_replay_request(
        world.concrete_request(UNLIMITED),
        fsl_replay::RefinementRead::name(&world.refinement()),
        vec![world.abstract_initial()],
        protocol_binding(world),
        cancel,
    )
}

/// `Run`, a protocol with an empty `run` sequence (S4 writes no node for an
/// `attempt` yet, QSL-1126) over the compare-and-set counter, and the refinement of the counter by it.
fn protocol_refinement() -> String {
    "profile p = \"filament.protocol.finite-global/v1\";\n\
     protocol Run using p over (k: Impl::Counter) on origin {\n\
     role w on Impl::Counter;\n\
     run sequence Main { }\n\
     finish Done as (d: Boolean) { true };\n\
     }\n\
     refinement CasRun using inf abstract Spec concrete Impl {\n\
     population Spec::counters from Impl::counters;\n\
     object Spec::Counter from Impl::Counter { value = self.value; }\n\
     step Impl::Counter::peek -> stutter;\n\
     step Impl::Run::Done -> stutter;\n\
     }"
    .to_owned()
}

/// FR-148-AC-2 (TC-553): an exhaustive protocol refinement settles as a
/// closed-scope but uncertified proof after exploring the concrete product.
#[trace("TC-553", "FR-148-AC-2")]
#[test]
fn a_twice_protocol_refinement_holds_uncertified() {
    let source = cas_twice(false, false);
    let world = World::with_internals(
        Variant {
            peek: false,
            // The concrete model declares its completed value=2 state as
            // intended terminal, matching the protocol's successful finish
            // after both `inc` attempts.
            intended_terminal: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract model subject is admitted");
    assert!(
        matches!(&outcome.safety, SafetyOutcome::HoldsUncertified { .. }),
        "unexpected safety outcome: {:?}",
        outcome.safety
    );
    let settled = settle_refinement_safety(
        &outcome.safety,
        &replay_request(&world, &Cancel::new()),
        &mut output_admission(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        settled.value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Uncertified,
        }
    ));
    assert_eq!(settled.basis(), SettlementBasis::ClosedScope);
}

/// FR-255-AC-29: a one-byte retention allowance stops a protocol refinement
/// at its first closure path, before that path is stored.
#[trace("FR-255-AC-29")]
#[test]
fn a_one_byte_retention_allowance_stops_a_protocol_refinement_at_its_first_closure_path() {
    use fsl_foundation::{budget::Budget, Setting};
    let source = cas_twice(false, false);
    let world = World::with_internals(
        Variant {
            peek: false,
            intended_terminal: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let run = |bound: Option<u64>| -> (SafetyOutcome, Budget) {
        let mut engines = fsl_analyze::analyze::EngineBounds::default();
        if let Some(bound) = bound {
            assert!(engines.set(Setting::AnalysisRetainedBytes, bound));
        }
        let retained = engines.item_budget(UNLIMITED, &Cancel::new());
        let outcome = check_refinement(
            RefinementCheckRequest {
                concrete_protocol_binding: None,
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                refinement: &world.refinement(),
                concrete: ModelSubject {
                    simulation: world.concrete_request(UNLIMITED),
                    proof_bounds: Vec::new(),
                },
                abstract_package: world.package(),
                abstract_initial: vec![world.abstract_initial()].into(),
                abstract_protocol_binding: Some(protocol_binding(&world)),
                max_depth: None,
                limits: ModelCheckLimits::default(),
                retained: Some(&retained),
            },
            &Cancel::new(),
        )
        .expect("the abstract protocol subject is admitted")
        .safety;
        (outcome, retained)
    };
    let (stopped, retained) = run(Some(1));
    assert_eq!(retained.consumed(Setting::AnalysisRetainedBytes), Some(0));
    let SafetyOutcome::Stopped { cause, limit, .. } = &stopped else {
        panic!("expected a stop, got {stopped:?}");
    };
    assert!(matches!(
        cause,
        fsl_replay::IncompleteCause::ResourceExhausted
    ));
    assert_eq!(
        *limit,
        Some(fsl_replay::ReachedLimit {
            limit: fsl_replay::ModelCheckLimit::AnalysisRetainedBytes,
            value: 1,
        })
    );
    assert_eq!(format!("{stopped:?}"), format!("{:?}", run(Some(1)).0));
    let (published, _) = run(None);
    assert!(
        matches!(published, SafetyOutcome::HoldsUncertified { .. }),
        "{published:?}"
    );
}

/// FR-899-AC-10 (TC-552): the weak `inc` requirement settles over protocol
/// candidate configurations even when the model mapping hides its value.
#[trace("TC-552", "FR-899-AC-10")]
#[test]
fn a_protocol_refinement_checks_hidden_fairness_state_liveness() {
    let source = cas_twice(false, false)
        .replace(
            "object Spec::Counter from Impl::Counter { value = self.value; }",
            "object Spec::Counter from Impl::Counter { }",
        )
        .replace(
            "step Impl::Counter::retryB -> stutter;",
            "step Impl::Counter::retryB -> stutter;\nensure fair weak Spec::Counter::inc;",
        );
    let world = World::with_internals(
        Variant {
            peek: false,
            intended_terminal: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    assert!(
        matches!(outcome.safety, SafetyOutcome::HoldsUncertified { .. }),
        "safety outcome: {:?}",
        outcome.safety
    );
    assert!(
        matches!(
            outcome.liveness,
            Some(fsl_replay::LivenessHalf::Checked(
                fsl_replay::ModelCheckOutcome::HoldsReduced { .. }
            ))
        ),
        "liveness outcome: {:?}",
        outcome.liveness
    );
}

/// FR-899-AC-10 (TC-552): `CasTwice`'s two concrete commits take the weak
/// `Spec::Counter::inc` class along a coherent protocol candidate run.
#[trace("TC-552", "FR-899-AC-10")]
#[test]
fn cas_twice_without_peek_holds_weak_abstract_inc_fairness() {
    let source = cas_twice(false, false).replace(
        "step Impl::Counter::retryB -> stutter;",
        "step Impl::Counter::retryB -> stutter;\nensure fair weak Spec::Counter::inc;",
    );
    let world = World::with_internals(
        Variant {
            peek: false,
            intended_terminal: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    assert!(
        matches!(outcome.safety, SafetyOutcome::HoldsUncertified { .. }),
        "safety outcome: {:?}",
        outcome.safety
    );
    assert!(
        matches!(
            outcome.liveness,
            Some(fsl_replay::LivenessHalf::Checked(
                fsl_replay::ModelCheckOutcome::HoldsReduced { .. }
            ))
        ),
        "liveness outcome: {:?}",
        outcome.liveness
    );
}

/// FR-148-AC-13 (TC-553): a uniquely admitted required clause with no
/// fairness rows adds no authored specification assumption.
#[trace("TC-553", "FR-148-AC-13")]
#[test]
fn a_required_temporal_clause_without_fairness_adds_no_authored_constraint() {
    let source = cas_twice(false, false)
        .replace(
            "profile p = \"filament.protocol.finite-global/v1\";",
            "profile p = \"filament.protocol.finite-global/v1\";\n\
             temporal Left using inf over (k: Spec::Counter) clock \"model-steps\" on origin { eventually holds(k.value >= 0) }",
        )
        .replace(
            "role w on Spec::Counter; scheduling adversarial;",
            "role w on Spec::Counter; requires temporal Left; scheduling adversarial;",
        );
    let world = World::with_internals(
        Variant {
            peek: false,
            intended_terminal: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let systems = open_protocol_systems(
        &world.refinement(),
        &world.concrete_request(UNLIMITED),
        world.package(),
        vec![world.abstract_initial()],
        protocol_binding(&world).over,
        &[],
    )
    .expect("the admitted protocol requirement opens");
    let protocol = systems
        .abstract_protocol
        .expect("the protocol subject opens");
    assert!(protocol.required_temporal_fairness().is_empty());
}

/// FR-148-AC-7 (TC-553): a protocol with adversarial scheduling cannot
/// establish a concrete weak-fairness assumption that excludes a paired
/// `peek` loop while a different concrete operation remains continuously
/// enabled.
#[trace("TC-553", "FR-148-AC-7")]
#[test]
fn a_stronger_concrete_assumption_never_settles_proved() {
    let source = cas_twice(true, false)
        .replace(
            "protocol Twice",
            "pre PeekPre using v on Impl::Counter::peek { self.value = 2 }\nprotocol Twice",
        )
        .replace(
            "step Impl::Counter::peek -> stutter;",
            "step Impl::Counter::peek -> stutter;\nassume fair weak whole Impl::Counter::beginA;",
        );
    let world = World::with_internals(
        Variant {
            peek: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    let SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(witness),
        ..
    } = &outcome.safety
    else {
        panic!(
            "a strengthened implementation assumption cannot be proved: {:?}",
            outcome.safety
        );
    };
    assert_eq!(
        witness.reason,
        fsl_replay::ProtocolAssumptionReason::Strengthened
    );
    assert!(witness.path.loop_entry.is_some());
    assert_eq!(witness.identities.len(), 1);
    // Pin only retained protocol keys, not an invented whole-witness wire.
    {
        use sha2::{Digest, Sha256};
        let mut bytes = vec![witness.path.protocol_initial.as_slice()];
        for step in &witness.path.steps {
            if let Some(protocol) = &step.protocol {
                bytes.push(protocol.as_slice());
            }
            bytes.push(step.protocol_post.as_slice());
        }
        let pins: Vec<_> = bytes
            .iter()
            .map(|bytes| (bytes.len(), format!("{:x}", Sha256::digest(bytes))))
            .collect();
        assert_eq!(
            pins.iter()
                .map(|(len, digest)| (*len, digest.as_str()))
                .collect::<Vec<_>>(),
            [
                (
                    1357,
                    "c7c45c26eeacff279147acd6eb681022c9d2150c5368adcc4d0868a3d1606938"
                ),
                (
                    1357,
                    "c7c45c26eeacff279147acd6eb681022c9d2150c5368adcc4d0868a3d1606938"
                ),
                (
                    546,
                    "74b2b02730a9a92db2d500ed0e6648fe299e04108f8ef81319d471c542b1c66b"
                ),
                (
                    1357,
                    "430adc2c8ef84f6e837db2540a2034c9f8323b9b44fe0c292ba2b7ffc4463926"
                ),
                (
                    1357,
                    "430adc2c8ef84f6e837db2540a2034c9f8323b9b44fe0c292ba2b7ffc4463926"
                ),
                (
                    546,
                    "e854318b4878e4adcad9149586a59ac6422bff5a2c9bd7659c5ad4460a9b0040"
                ),
                (
                    1354,
                    "56969593facd33e7c8bec23335ec16e0e6c4f9d96f68cf3a32517f7128859c98"
                ),
                // Done's identity excludes the wrapper's recovery_summary (FR-217).
                (
                    160,
                    "b1793ffa2bbd0ae9c61b441fb91ff02beaaadb675267ee8fa76fbc73e37a57e9"
                ),
                (
                    939,
                    "f9448c8cc1b537d69ed786428848a838cb10a38a28e8deb7cf9ee68623d4fdf7"
                ),
                (
                    939,
                    "f9448c8cc1b537d69ed786428848a838cb10a38a28e8deb7cf9ee68623d4fdf7"
                ),
            ]
        );
    }
    assert!(matches!(
        replay_protocol_assumption_witness(
            &replay_request(&world, &filament_exact::Cancel::new()),
            witness
        )
        .expect("typed lasso replay runs"),
        ProtocolAssumptionReplaySettlement::Reproduced
    ));
    let mut stale = witness.as_ref().clone();
    stale.path.loop_entry = Some(usize::MAX);
    assert!(matches!(
        replay_protocol_assumption_witness(
            &replay_request(&world, &filament_exact::Cancel::new()),
            &stale
        )
        .expect("a stale assumption lasso settles by parity"),
        ProtocolAssumptionReplaySettlement::Inconclusive(_)
    ));
}

/// FR-255-AC-47 (QSL-3573): a replay over a protocol system stores no closure
/// path past its `analysis.retained_bytes` allowance and expands no more
/// transitions than the published `model_check.max_transitions` for a direct
/// caller: with one byte, `check_protocol_initial` stops at its first closure
/// path naming the limit. The assumption-witness replay charges the closure
/// states it stores, the root first, through the same allowance: one byte
/// stops it at the root.
#[trace("FR-255-AC-47")]
#[test]
fn a_direct_protocol_check_stops_at_the_retained_allowance() {
    let source = cas_twice(true, false)
        .replace(
            "protocol Twice",
            "pre PeekPre using v on Impl::Counter::peek { self.value = 2 }\nprotocol Twice",
        )
        .replace(
            "step Impl::Counter::peek -> stutter;",
            "step Impl::Counter::peek -> stutter;\nassume fair weak whole Impl::Counter::beginA;",
        );
    let world = World::with_internals(
        Variant {
            peek: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done","Spec::Twice::a1"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    let SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(witness),
        ..
    } = &outcome.safety
    else {
        panic!("the strengthened assumption is not established");
    };
    let systems = open_protocol_systems(
        &world.refinement(),
        &world.concrete_request(UNLIMITED),
        world.package(),
        vec![world.abstract_initial()],
        protocol_binding(&world).over,
        &[],
    )
    .expect("the assumption lasso replays over its admitted systems");
    let protocol = systems.abstract_protocol.as_ref().expect("a protocol side");
    let reached = fsl_replay::ReachedLimit {
        limit: fsl_replay::ModelCheckLimit::AnalysisRetainedBytes,
        value: 1,
    };
    assert_eq!(
        fsl_replay::refinement::protocol_replay_transitions(protocol),
        (100_000_000, 0)
    );
    assert_eq!(
        fsl_replay::refinement::protocol_replay_retained(protocol)
            .bound(fsl_foundation::Setting::AnalysisRetainedBytes),
        Some(4_294_967_296)
    );
    assert_eq!(fsl_replay::value_check::DEFAULT_MAX_CASES, 1_048_576);
    fsl_replay::refinement::protocol_bound_replay_retained(protocol, 1);
    let initial = systems
        .concrete
        .initial_states()
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let verdict = check_protocol_initial(
        &world.refinement(),
        &systems.concrete,
        &systems.abstract_system,
        protocol,
        0,
        initial.state(),
    )
    .expect("the initial state settles")
    .verdict;
    assert!(
        matches!(&verdict, StepVerdict::Stopped(stop) if *stop == reached),
        "{verdict:?}"
    );
    // The replay stores the root it queues, so one byte stops it there.
    fsl_replay::refinement::protocol_bound_replay_retained(protocol, 1);
    let retained = fsl_replay::refinement::protocol_replay_retained(protocol);
    let bounded_replay_cancel = Cancel::new();
    let mut bounded_replay = replay_request(&world, &bounded_replay_cancel);
    bounded_replay.retained = Some(&retained);
    assert!(matches!(
        replay_protocol_assumption_witness(&bounded_replay, witness).expect("the replay settles"),
        ProtocolAssumptionReplaySettlement::Stopped(actual) if actual == reached
    ));
    fsl_replay::refinement::protocol_bound_replay_retained(protocol, 4_294_967_296);
    let retained = fsl_replay::refinement::protocol_replay_retained(protocol);
    let bounded_replay_cancel = Cancel::new();
    let mut bounded_replay = replay_request(&world, &bounded_replay_cancel);
    bounded_replay.retained = Some(&retained);
    assert!(!matches!(
        replay_protocol_assumption_witness(&bounded_replay, witness).expect("the replay settles"),
        ProtocolAssumptionReplaySettlement::Stopped(_)
    ));
}

/// FR-255-AC-47 (QSL-3573): the assumption-witness replay charges each state
/// of a non-empty internal initial closure to `analysis.retained_bytes`. With
/// the first step (`a1`) internal, the closure to the state after it holds the
/// root and one successor: an allowance of the root's bytes admits the root
/// and stops at the successor, naming the allowance.
#[trace("FR-255-AC-47")]
#[test]
fn a_witness_replay_over_a_non_empty_initial_closure_stops_at_the_retained_allowance() {
    let source = cas_twice(true, false)
        .replace(
            "protocol Twice",
            "pre PeekPre using v on Impl::Counter::peek { self.value = 2 }\nprotocol Twice",
        )
        .replace(
            "step Impl::Counter::peek -> stutter;",
            "step Impl::Counter::peek -> stutter;\nassume fair weak whole Impl::Counter::beginA;",
        );
    let world = World::with_internals(
        Variant {
            peek: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done","Spec::Twice::a1"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    let SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(witness),
        ..
    } = &outcome.safety
    else {
        panic!("the strengthened assumption is not established");
    };
    let systems = open_protocol_systems(
        &world.refinement(),
        &world.concrete_request(UNLIMITED),
        world.package(),
        vec![world.abstract_initial()],
        protocol_binding(&world).over,
        &[],
    )
    .expect("the assumption lasso replays over its admitted systems");
    let protocol = systems.abstract_protocol.as_ref().expect("a protocol side");
    let root = fsl_replay::refinement::protocol_initial(protocol)
        .next()
        .expect("a root")
        .expect("the root opens");
    let (root_key, _) =
        fsl_replay::refinement::protocol_state_key(protocol, &root).expect("the root has a key");
    let expansion =
        fsl_replay::refinement::protocol_successors(protocol, &root).expect("the root expands");
    let (_, after) = expansion
        .successors
        .into_iter()
        .find(|(transition, _)| {
            fsl_replay::refinement::protocol_transition_class(protocol, transition)
                .is_some_and(|class| class.as_str() == "Twice::a1")
        })
        .expect("the root has the internal step a1");
    let (target, _) = fsl_replay::refinement::protocol_state_key(protocol, &after)
        .expect("the successor has a key");
    let mut witness = witness.clone();
    witness.path.protocol_initial = target;
    let node_bytes = |key: &[u8]| {
        256_u64
            + key.len() as u64
            + std::mem::size_of::<fsl_eval::simulation::protocol::ProtocolTransition>() as u64
    };
    let reached = |bound| fsl_replay::ReachedLimit {
        limit: fsl_replay::ModelCheckLimit::AnalysisRetainedBytes,
        value: bound,
    };
    // The root alone is more than one byte.
    fsl_replay::refinement::protocol_bound_replay_retained(protocol, 1);
    let retained = fsl_replay::refinement::protocol_replay_retained(protocol);
    let bounded_replay_cancel = Cancel::new();
    let mut bounded_replay = replay_request(&world, &bounded_replay_cancel);
    bounded_replay.retained = Some(&retained);
    let expected = reached(1);
    assert!(matches!(
        replay_protocol_assumption_witness(&bounded_replay, &witness).expect("the replay settles"),
        ProtocolAssumptionReplaySettlement::Stopped(actual) if actual == expected
    ));
    // The root fits exactly; the closure's successor does not.
    let allowance = node_bytes(&root_key);
    fsl_replay::refinement::protocol_bound_replay_retained(protocol, allowance);
    let retained = fsl_replay::refinement::protocol_replay_retained(protocol);
    let bounded_replay_cancel = Cancel::new();
    let mut bounded_replay = replay_request(&world, &bounded_replay_cancel);
    bounded_replay.retained = Some(&retained);
    let expected = reached(allowance);
    assert!(matches!(
        replay_protocol_assumption_witness(&bounded_replay, &witness).expect("the replay settles"),
        ProtocolAssumptionReplaySettlement::Stopped(actual) if actual == expected
    ));
    assert_eq!(
        fsl_replay::refinement::protocol_replay_retained(protocol)
            .consumed(fsl_foundation::Setting::AnalysisRetainedBytes),
        Some(allowance)
    );
    // Under the default allowance the closure is stored whole.
    fsl_replay::refinement::protocol_bound_replay_retained(protocol, 4_294_967_296);
    let retained = fsl_replay::refinement::protocol_replay_retained(protocol);
    let bounded_replay_cancel = Cancel::new();
    let mut bounded_replay = replay_request(&world, &bounded_replay_cancel);
    bounded_replay.retained = Some(&retained);
    assert!(!matches!(
        replay_protocol_assumption_witness(&bounded_replay, &witness).expect("the replay settles"),
        ProtocolAssumptionReplaySettlement::Stopped(_)
    ));
}

/// FR-148-AC-6 (TC-553): the protocol's derived weak whole scheduler
/// constraint is checked over protocol transitions and implies the matching
/// concrete weak whole operation assumption on the paired product.
#[trace("TC-553", "FR-148-AC-6")]
#[test]
fn protocol_scheduler_fairness_can_imply_a_concrete_assumption() {
    let source = cas_twice(false, false)
        .replace(
            "role w on Spec::Counter; scheduling adversarial;",
            "role w on Spec::Counter;",
        )
        .replace(
            "step Impl::Counter::commitB -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitB -> Spec::Counter::inc(self);\nassume fair weak whole Impl::Counter::commitA;",
        );
    let world = World::with_internals(
        Variant {
            peek: false,
            intended_terminal: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    assert!(
        matches!(outcome.safety, SafetyOutcome::HoldsUncertified { .. }),
        "the protocol scheduler fairness establishes the concrete assumption: {:?}",
        outcome.safety
    );
}

/// FR-148-AC-8 (TC-553): only the exact directly required temporal clause's
/// left operation class belongs to specification assumptions; an unrelated
/// right clause is excluded.
fn ac8_two_class_source() -> String {
    let source = cas_twice(true, true)
        .replace(
            "run sequence Main {\n\
         attempt a1 by w on Spec::Counter::inc contracts [] as (r1: Spec::Counter) { true };\n\
         attempt a2 by w on Spec::Counter::inc contracts [] as (r2: Spec::Counter) { true };\n\
         }",
            "run repeat Loop by w visible () while { true } sequence Main { attempt left by w on Spec::Counter::inc contracts [] as (r: Spec::Counter) { true }; }",
        )
        .replace(
            "role w on Spec::Counter; scheduling adversarial;",
            "role w on Spec::Counter; requires temporal Left; scheduling adversarial;",
        )
        .replace(
            "object Spec::Counter from Impl::Counter { value = self.value; }",
            "object Spec::Counter from Impl::Counter { }",
        )
        .replace(
            "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitA -> stutter;\n\
         assume fair weak whole Impl::Counter::commitA;",
        );
    source
        .replace(
            "step Impl::Counter::commitB -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitB -> stutter;",
        )
        .replace(
            "step Impl::Counter::peek -> stutter;",
            "step Impl::Counter::peek -> Spec::Counter::inc(self);\n\
         assume fair weak whole Impl::Counter::peek;",
        )
        .replace(
            "profile p = \"filament.protocol.finite-global/v1\";\n",
            "profile p = \"filament.protocol.finite-global/v1\";\n\
             temporal Left using inf over (k: Spec::Counter) clock \"model-steps\" on origin { fair weak whole Spec::Counter::inc; eventually holds(k.value >= 0) }\n\
             temporal Right using inf over (k: Spec::Counter) clock \"model-steps\" on origin { fair strong each Spec::Counter::inc; eventually holds(k.value >= 0) }\n",
        )
}

#[trace("TC-553", "FR-148-AC-8")]
#[test]
fn one_protocol_class_does_not_imply_a_second_concrete_operation_assumption() {
    let source = ac8_two_class_source();
    let world = World::with_internals(
        Variant {
            peek: true,
            lost_update: true,
            disable_begin: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let mut snapshots = world.snapshot_provision().clone();
    let original = world.concrete_initial();
    let mut initial_snapshot: serde_json::Value = serde_json::from_slice(
        snapshots
            .get(&original)
            .expect("the original concrete snapshot is provisioned"),
    )
    .expect("the original concrete snapshot is JSON");
    initial_snapshot["populations"][0]["objects"][0]["fields"]["busyA"]["boolean"] =
        serde_json::json!(true);
    let bytes = initial_snapshot.to_string().into_bytes();
    let initial = fsl_semantics::model::observation::document_reference(&bytes)
        .expect("the modified snapshot names itself");
    snapshots.insert(initial.clone(), bytes);
    let mut concrete = world.concrete_request(UNLIMITED);
    concrete.snapshots = &snapshots;
    concrete.initial = vec![initial];
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: concrete.clone(),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    let SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(witness),
        ..
    } = &outcome.safety
    else {
        panic!(
            "the unmatched concrete assumption cannot be proved: {:?}",
            outcome.safety
        );
    };
    assert_eq!(
        witness.reason,
        fsl_replay::ProtocolAssumptionReason::Strengthened
    );
    let loop_entry = witness
        .path
        .loop_entry
        .expect("the witness has a paired lasso");
    assert!(
        witness.identities.iter().any(|identity| {
            identity.side == fsl_replay::AssumptionSide::Implementation
                && identity.origin == fsl_replay::AssumptionOrigin::Authored
                && matches!(identity.target, fsl_replay::AssumptionTarget::Model(_))
        }),
        "the unmet concrete operation keeps its checked model identity: {:?}",
        witness.identities
    );
    let left = world
        .package()
        .checked()
        .temporal_clauses()
        .iter()
        .find(|clause| clause.clause().name() == "Left")
        .expect("the required Left clause is admitted");
    let right = world
        .package()
        .checked()
        .temporal_clauses()
        .iter()
        .find(|clause| clause.clause().name() == "Right")
        .expect("the unrelated Right clause is admitted");
    let left_key = left.identity();
    let right_key = right.identity();
    assert!(
        witness.identities.iter().any(|identity| {
            identity.side == fsl_replay::AssumptionSide::Specification
                && identity.origin == fsl_replay::AssumptionOrigin::Authored
                && matches!(
                    &identity.target,
                    fsl_replay::AssumptionTarget::RequiredTemporal { clause, constraint, .. }
                        if clause == left_key
                            && constraint == &left.clause().fairness()[0]
                            && constraint.operation().name() == "inc"
                )
        }),
        "the required Left source is typed exactly: {:?}",
        witness.identities
    );
    assert!(
        !witness.identities.iter().any(|identity| {
            matches!(
                &identity.target,
                fsl_replay::AssumptionTarget::RequiredTemporal { clause, .. }
                    if clause == right_key
            )
        }),
        "the unrelated Right clause contributes no assumption: {:?}",
        witness.identities
    );
    let peek = operation_identity_text(&key(crate::refinement_fixture::CAS, "Counter/peek"))
        .expect("the concrete peek identity is canonical");
    assert!(witness.path.steps[loop_entry..].iter().any(|step| {
        step.concrete
            .as_ref()
            .and_then(fsl_replay::ConcreteTransition::application)
            .is_some_and(|transition| transition.operation() == peek)
    }));
    let commit = operation_identity_text(&key(crate::refinement_fixture::CAS, "Counter/commitA"))
        .expect("the unmet commit identity is canonical");
    assert!(!witness.path.steps[loop_entry..].iter().any(|step| {
        step.concrete
            .as_ref()
            .and_then(fsl_replay::ConcreteTransition::application)
            .is_some_and(|transition| transition.operation() == commit)
    }));
    let native_replay_cancel = Cancel::new();
    let native_replay = native_replay_request(
        concrete,
        fsl_replay::RefinementRead::name(&world.refinement()),
        vec![world.abstract_initial()],
        protocol_binding(&world),
        &native_replay_cancel,
    );
    assert!(matches!(
        replay_protocol_assumption_witness(&native_replay, witness)
            .expect("typed lasso replay runs"),
        ProtocolAssumptionReplaySettlement::Reproduced
    ));
}

/// FR-148-AC-8 (TC-553): an exploration budget that cuts off the protocol
/// product cannot be reported as a proved assumption relation.
#[trace("TC-553", "FR-148-AC-8")]
#[test]
fn a_protocol_product_limit_stops_assumption_decision_incomplete() {
    let world = World::with_internals(
        Variant {
            peek: true,
            lost_update: true,
            disable_begin: true,
            ..Variant::CAS
        },
        &ac8_two_class_source(),
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_transitions = 1;
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits,
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    assert!(
        matches!(
            outcome.safety,
            SafetyOutcome::Stopped {
                cause: fsl_replay::IncompleteCause::ResourceExhausted,
                limit: Some(fsl_replay::ReachedLimit {
                    limit: fsl_replay::ModelCheckLimit::MaxTransitions,
                    value: 1
                }),
                ..
            }
        ),
        "a product limit is incomplete, never proved: {:?}",
        outcome.safety
    );
}

fn ac9_toggle_source(spec_kind: &str, impl_kind: &str) -> String {
    format!(
        "profile p = \"filament.protocol.finite-global/v1\";\n\
         temporal Left using inf over (k: Spec::Counter) clock \"model-steps\" on origin {{ fair {spec_kind} whole Spec::Counter::inc; eventually holds(k.value = 0 or k.value = 1) }}\n\
         protocol Twice using p over (c: Spec::Counter) on origin {{\n\
         role w on Spec::Counter;\n\
         requires temporal Left; scheduling adversarial;\n\
         run repeat Loop by w visible () while {{ true }} sequence Main {{\n\
         event Select by w as (one: Boolean) {{ one = (c.value = 1) }};\n\
         choice Pick by w visible (one) {{\n\
         case Zero when {{ not one }} sequence AtZero {{ attempt Tick0 by w on Spec::Counter::tick0 contracts [] as (r0: Spec::Counter) {{ true }}; }}\n\
         case One when {{ one }} sequence AtOne {{ event Choose by w as (take: Boolean) {{ true }}; choice Advance by w visible (take) {{ case Toggle when {{ not take }} sequence Toggle {{ attempt Tick1 by w on Spec::Counter::tick1 contracts [] as (r1: Spec::Counter) {{ true }}; }} case Increment when {{ take }} sequence Increment {{ attempt TryInc by w on Spec::Counter::inc contracts [] as (ri: Spec::Counter) {{ true }}; }} }} }}\n\
         }}\n\
         }}\n\
         finish Done as (d: Boolean) {{ true }};\n\
         }}\n\
         refinement CasTwice using inf abstract Spec::Twice concrete Impl {{\n\
         population Spec::counters from Impl::counters;\n\
         object Spec::Counter from Impl::Counter {{ value = self.value; }}\n\
         step Impl::Counter::tick0 -> Spec::Counter::tick0(self);\n\
         step Impl::Counter::tick1 -> Spec::Counter::tick1(self);\n\
         step Impl::Counter::inc -> stutter;\n\
         assume fair {impl_kind} each Impl::Counter::inc;\n\
         }}"
    )
}

/// FR-148-AC-9 (TC-553): a directly required strong-each operation class
/// entails the implementation's weak-whole assumption over the same finite
/// operation domain.
#[trace("TC-553", "FR-148-AC-9")]
#[test]
fn required_strong_each_fairness_implies_concrete_weak_whole() {
    let source = ac9_toggle_source("strong", "weak");
    let world = World::with_internals(
        Variant {
            peek: false,
            fairness_toggle: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done","Spec::Twice::Select","Spec::Twice::Choose"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    assert!(
        matches!(outcome.safety, SafetyOutcome::HoldsUncertified { .. }),
        "strong each specification fairness establishes weak whole implementation fairness: {:?}",
        outcome.safety
    );
}

/// FR-148-AC-9 (TC-553): a weak-whole specification assumption does not
/// establish strong-each implementation fairness when `inc` is enabled only
/// every other toggle state.
#[trace("TC-553", "FR-148-AC-9", "FR-144-AC-9")]
#[test]
fn required_weak_whole_fairness_does_not_imply_concrete_strong_each() {
    let source = ac9_toggle_source("weak", "strong");
    let world = World::with_internals(
        Variant {
            peek: false,
            fairness_toggle: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done","Spec::Twice::Select","Spec::Twice::Choose"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    let SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(witness),
        ..
    } = &outcome.safety
    else {
        panic!(
            "weak whole cannot establish strong each: {:?}",
            outcome.safety
        );
    };
    assert_eq!(
        witness.reason,
        fsl_replay::ProtocolAssumptionReason::Strengthened
    );
    assert!(witness.identities.iter().any(|identity| {
        identity.side == fsl_replay::AssumptionSide::Specification
            && matches!(
                &identity.target,
                fsl_replay::AssumptionTarget::RequiredTemporal { constraint, .. }
                    if constraint.kind() == filament_semantic_value::fairness::FairnessKind::Weak
                        && constraint.granularity() == filament_semantic_value::fairness::FairnessGranularity::Whole
                        && constraint.operation().name() == "inc"
            )
    }));
    let left_key = world
        .package()
        .checked()
        .temporal_clauses()
        .iter()
        .find(|clause| clause.clause().name() == "Left")
        .expect("the required Left clause is admitted")
        .identity();
    assert!(witness.identities.iter().any(|identity| {
        identity.side == fsl_replay::AssumptionSide::Specification
            && matches!(
                &identity.target,
                fsl_replay::AssumptionTarget::RequiredTemporal { clause, .. }
                    if clause == left_key
            )
    }));
    assert!(witness.identities.iter().any(|identity| {
        identity.side == fsl_replay::AssumptionSide::Implementation
            && identity.origin == fsl_replay::AssumptionOrigin::Authored
            && identity.kind == filament_semantic_value::fairness::FairnessKind::Strong
            && identity.granularity == filament_semantic_value::fairness::FairnessGranularity::Each
            && matches!(
                &identity.target,
                fsl_replay::AssumptionTarget::Model(constraint)
                    if constraint.operation().name() == "inc"
            )
            && matches!(
                &identity.selected,
                Some(fsl_replay::AssumptionSelectedMember::Model(transition))
                    if transition.operation().contains("inc")
            )
    }));
    let loop_entry = witness.path.loop_entry.expect("the witness lasso closes");
    assert!(witness.path.steps[loop_entry..].iter().any(|step| {
        step.concrete
            .as_ref()
            .and_then(fsl_replay::ConcreteTransition::application)
            .is_some_and(|transition| transition.operation().contains("tick0"))
    }));
    assert!(witness.path.steps[loop_entry..].iter().any(|step| {
        step.concrete
            .as_ref()
            .and_then(fsl_replay::ConcreteTransition::application)
            .is_some_and(|transition| transition.operation().contains("tick1"))
    }));
    assert!(!witness.path.steps[loop_entry..].iter().any(|step| {
        step.concrete
            .as_ref()
            .and_then(fsl_replay::ConcreteTransition::application)
            .is_some_and(|transition| transition.operation().contains("inc"))
    }));
    assert!(matches!(
        replay_protocol_assumption_witness(
            &replay_request(&world, &filament_exact::Cancel::new()),
            witness
        )
        .expect("the paired witness replays"),
        ProtocolAssumptionReplaySettlement::Reproduced
    ));

    let replay_cancel = Cancel::new();
    let mut replay = replay_request(&world, &replay_cancel);
    let mut stale_safety = copied_assumption_safety(&outcome.safety);
    let settled = settle_refinement_safety_with_assumption_replay(
        outcome.safety,
        &replay,
        &mut output_admission(),
    )
    .expect("the fixture native construction succeeds");
    assert_eq!(settled.label(), fsl_replay::ResultLabel::Inconclusive);
    assert_eq!(settled.basis(), SettlementBasis::Unsettled);
    assert!(matches!(
        settled.value(),
        TerminalValue::Inconclusive(
            fsl_replay::InconclusiveCause::ProtocolAssumptionNotEstablished(ref settled_witness)
        ) if settled_witness.reason == fsl_replay::ProtocolAssumptionReason::Strengthened
    ));

    let SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(stale_witness),
        ..
    } = &mut stale_safety
    else {
        unreachable!("the engine returned an undecided assumption witness")
    };
    stale_witness.path.loop_entry = Some(usize::MAX);
    let parity = settle_refinement_safety_with_assumption_replay(
        stale_safety,
        &replay,
        &mut output_admission(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        parity.value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::ReplayParity(_))
    ));

    let mut limited = ModelCheckLimits::default();
    limited.limits.max_transitions = 1;
    let limited_outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: limited,
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the limited subject is admitted");
    assert!(matches!(
        &limited_outcome.safety,
        SafetyOutcome::Stopped {
            limit: Some(reached),
            ..
        } if reached.limit == fsl_replay::ModelCheckLimit::MaxTransitions
            && reached.value == 1
    ));
    replay.limits = limited;
    let incomplete = settle_refinement_safety_with_assumption_replay(
        limited_outcome.safety,
        &replay,
        &mut output_admission(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        incomplete.value(),
        TerminalValue::Incomplete(fsl_replay::IncompleteCause::LimitReached {
            limit: fsl_replay::ModelCheckLimit::MaxTransitions,
            value: 1,
            ..
        })
    ));
    // FR-127 V-7: a limit stop settles `resource-incomplete` with basis
    // `unavailable`; only an inconclusive verdict is `unsettled`.
    assert_eq!(incomplete.basis(), SettlementBasis::Unavailable);
}

/// FR-148-AC-14 (TC-553): a satisfied refinement `ensure` remains a
/// guarantee and does not enter the implementation or protocol assumption
/// sets used to decide the relation.
#[trace("TC-553", "FR-148-AC-14")]
#[test]
fn a_satisfied_ensure_does_not_change_the_assumption_relation() {
    let base = ac9_toggle_source("strong", "weak");
    let with_ensure = base.replace(
        "assume fair weak each Impl::Counter::inc;",
        "assume fair weak each Impl::Counter::inc;\nensure fair weak whole Spec::Counter::inc;",
    );
    let run = |source: &str| {
        let world = World::with_internals(
            Variant {
                peek: false,
                fairness_toggle: true,
                ..Variant::CAS
            },
            source,
            serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done","Spec::Twice::Select","Spec::Twice::Choose"]}]),
        );
        let outcome = check_refinement(
            RefinementCheckRequest {
                concrete_protocol_binding: None,
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                refinement: &world.refinement(),
                concrete: ModelSubject {
                    simulation: world.concrete_request(UNLIMITED),
                    proof_bounds: Vec::new(),
                },
                abstract_package: world.package(),
                abstract_initial: vec![world.abstract_initial()].into(),
                abstract_protocol_binding: Some(protocol_binding(&world)),
                max_depth: None,
                limits: ModelCheckLimits::default(),
                retained: None,
            },
            &Cancel::new(),
        )
        .expect("the abstract protocol subject is admitted");
        assert!(matches!(
            outcome.safety,
            SafetyOutcome::HoldsUncertified { .. }
        ));
        let systems = open_protocol_systems(
            &world.refinement(),
            &world.concrete_request(UNLIMITED),
            world.package(),
            vec![world.abstract_initial()],
            protocol_binding(&world).over,
            &[],
        )
        .expect("the required clause source opens");
        let authored_sources = systems
            .abstract_protocol
            .as_ref()
            .expect("the abstract protocol opens")
            .required_temporal_fairness()
            .to_vec();
        let implementation_assumptions: Vec<_> = world
            .refinement()
            .facts()
            .concrete_operation_fairness()
            .cloned()
            .collect();
        let specification_guarantees: Vec<_> = world
            .refinement()
            .facts()
            .abstract_operation_fairness()
            .cloned()
            .collect();
        (
            outcome.safety,
            implementation_assumptions,
            specification_guarantees,
            authored_sources,
        )
    };
    let without = run(&base);
    let with = run(&with_ensure);
    assert!(matches!((&without.0, &with.0),
        (SafetyOutcome::HoldsUncertified { stats: left }, SafetyOutcome::HoldsUncertified { stats: right })
            if left == right));
    assert_eq!(without.1, with.1);
    assert_eq!(without.3, with.3);
    assert_eq!(without.2.len(), 0);
    assert_eq!(with.2.len(), 1);
}

/// FR-148-AC-10 (TC-553): a TSO flush fairness member participates in
/// the assumption relation and its paired lasso replays.
#[trace("TC-553", "FR-148-AC-10", "FR-145-AC-7")]
#[test]
fn tso_flush_fairness_replays_against_an_unmet_inc_assumption() {
    let variant = Variant {
        lost_update: true,
        peek: false,
        disable_begin: true,
        tick: true,
        inc: true,
        ..Variant::CAS
    };
    let world_source = "refinement Base using inf abstract Spec concrete Impl {\n\
         population Spec::counters from Impl::counters;\n\
         object Spec::Counter from Impl::Counter { value = self.value; }\n\
         step Impl::Counter::tick -> Spec::Counter::inc(self);\n\
         step Impl::Counter::inc -> stutter;\n\
         }";
    let world = World::with(variant, world_source);
    let documents = crate::litmus::CellDocuments::new();
    let run = format!(
        "parallel Both memory tso {{ \
         branch writer repeat Tick by w visible () while {{ true }} sequence Writer {{ {} }} \
         branch reader sequence Reader {{ {} }} }} \
         join all [writer, reader];",
        crate::litmus::attempt("Tick", "w", "Cell::set", "relaxed", "IsX, StoreOne"),
        crate::litmus::attempt("Add", "r", "Cell::add", "relaxed", "AddReady, AddStays"),
    );
    let body = format!(
        "model Impl = \"{CAS}\";\n\
         pre IsX using v on M::Cell::set {{ self.id = 0 }}\n\
         post StoreOne using v on M::Cell::set {{ self.v = 1 }}\n\
         pre AddReady using v on M::Cell::add {{ self.id = 0 and self.v = 1 }}\n\
         post AddStays using v on M::Cell::add {{ self.v = pre(self.v) }}\n\
         pre TickReady using v on Impl::Counter::tick {{ self.value < 2 }}\n\
         post TickOne using v on Impl::Counter::tick {{ self.value = 1 }}\n\
         pre IncReady using v on Impl::Counter::inc {{ self.value = 1 }}\n\
         post IncStays using v on Impl::Counter::inc {{ self.value = pre(self.value) }}\n\
         {}\
         refinement Same using t0 abstract M::Twice concrete Impl {{\
         population M::cells from Impl::counters;\
         object M::Cell from Impl::Counter {{ id = self.id; }}\
         step Impl::Counter::tick -> M::Cell::set(self);\
         step Impl::Counter::inc -> stutter;\
         assume fair weak whole Impl::Counter::inc;\
         }}",
        crate::litmus::protocol("Twice", &run)
            .replace("using v", "using pp")
            .replace("over (k: M::Core)", "over (k: M::Cell)")
            .replace(
                "role c on M::Core;",
                "role r on M::Cell;\nscheduling adversarial;"
            ),
    );
    let mut package_provision = world.package_provision().clone();
    package_provision
        .append(documents.packages.clone())
        .expect("the package provisions have unique identities");
    let checked = crate::litmus::protocol_package_with_provisions(
        &body,
        package_provision,
        serde_json::json!([{"refinement":"Same","internal":[
            "M::Twice::Done",
            "M::Twice::Tick",
            "M::Twice::Add",
            "fork M::Twice::Both",
            "join M::Twice::Both",
            "memory flush"
        ]}]),
    );
    let refinement = fsl_replay::SourceRefinement::new(
        checked
            .checked()
            .refinements()
            .first()
            .expect("the protocol refinement is checked"),
        checked
            .checker_record()
            .refinement_facts()
            .first()
            .expect("the protocol refinement has facts"),
    );
    let mut snapshots = world.snapshot_provision().clone();
    snapshots.extend(documents.snapshots.clone());
    let mut package_provision = world.package_provision().clone();
    package_provision
        .append(documents.packages.clone())
        .expect("the package provisions have unique identities");
    let concrete_request = fsl_eval::simulation::model::ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(&checked),
        packages: &package_provision,
        snapshots: &snapshots,
        initial: vec![world.concrete_initial()],
        universes: vec![fsl_eval::simulation::model::PopulationUniverse {
            population: key(CAS, "counters"),
            keys: world.object_keys().to_vec(),
        }],
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            expansion: fsl_eval::simulation::model::ExpansionLimits {
                max_candidates: 1_000_000,
            },
            meter: UNLIMITED,
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let abstract_initial = vec![documents.initial.clone()];
    let abstract_over = fsl_eval::model_subject::ModelInstance {
        population: crate::litmus::key("cells"),
        key: "c".to_owned(),
    };
    let native_replay_cancel = Cancel::new();
    let native_replay = native_replay_request(
        concrete_request.clone(),
        fsl_replay::RefinementRead::name(&refinement),
        abstract_initial.clone(),
        selected_binding(&checked, &refinement, abstract_over.clone()),
        &native_replay_cancel,
    );
    let preopened = open_protocol_systems(
        &refinement,
        &concrete_request,
        &checked,
        abstract_initial.clone(),
        abstract_over.clone(),
        &[],
    )
    .expect("the abstract TSO protocol system opens");
    let concrete = ModelSubject {
        simulation: concrete_request,
        proof_bounds: Vec::new(),
    };
    let request = RefinementCheckRequest {
        concrete_protocol_binding: None,
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        refinement: &refinement,
        concrete,
        abstract_package: &checked,
        abstract_initial: abstract_initial.clone().into(),
        abstract_protocol_binding: Some(selected_binding(
            &checked,
            &refinement,
            abstract_over.clone(),
        )),
        max_depth: None,
        limits: ModelCheckLimits::default(),
        retained: None,
    };
    let memory_fairness = fsl_replay::refinement::protocol_environment_fairness(
        preopened
            .abstract_protocol
            .as_ref()
            .expect("protocol system is present"),
    )
    .expect("environment fairness resolves");
    assert!(memory_fairness.iter().any(|fairness| {
        fairness.origin() == fsl_eval::simulation::protocol::FairnessOrigin::Memory
            && matches!(
                fairness.target(),
                fsl_eval::simulation::protocol::ProtocolTarget::MemoryStep { step: "flush", .. }
            )
    }));
    let outcome = check_refinement(request, &Cancel::new())
        .expect("the abstract TSO protocol subject is admitted");
    let SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(witness),
        ..
    } = &outcome.safety
    else {
        panic!(
            "the TSO flush lasso must violate concrete inc fairness: {:?}",
            outcome.safety
        );
    };
    assert_eq!(
        witness.reason,
        fsl_replay::ProtocolAssumptionReason::Strengthened
    );
    let loop_entry = witness
        .path
        .loop_entry
        .expect("strengthening witness has a loop");
    let protocol_steps: Vec<_> = witness
        .path
        .steps
        .iter()
        .filter_map(|step| step.protocol.as_ref())
        .map(|bytes| serde_json::from_slice::<serde_json::Value>(bytes).ok())
        .collect();
    assert!(
        witness
            .path
            .steps
            .iter()
            .skip(loop_entry)
            .filter_map(|step| step.protocol.as_ref())
            .filter_map(|bytes| serde_json::from_slice::<serde_json::Value>(bytes).ok())
            .any(|step| {
                step["step"] == "memory"
                    && step["memory_step"]["step"] == "flush"
                    && step["memory_step"]["thread"]["steps"][0]["branch"] == "writer"
            }),
        "paired AC-10 loop must retain the writer flush; protocol transitions: {protocol_steps:?}"
    );
    assert!(witness.identities.iter().any(|identity| {
        identity.side == fsl_replay::AssumptionSide::Specification
            && identity.origin == fsl_replay::AssumptionOrigin::Memory
            && matches!(identity.target, fsl_replay::AssumptionTarget::Protocol(ref fairness)
                if matches!(fairness.target(), fsl_eval::simulation::protocol::ProtocolTarget::MemoryStep {
                    step: "flush", branch, ..
                } if branch == "writer"))
            && matches!(identity.selected, Some(fsl_replay::AssumptionSelectedMember::Protocol(
                fsl_replay::ProtocolClassKey::Thread(_)
            )))
    }), "expected selected memory fairness identity in {:?}; fairness {:?}; protocol steps {:?}", witness.identities, memory_fairness, protocol_steps);
    assert!(witness.identities.iter().any(|identity| {
        identity.side == fsl_replay::AssumptionSide::Implementation
            && matches!(identity.target, fsl_replay::AssumptionTarget::Model(ref fairness)
                if fairness.operation().name() == "inc")
    }));
    let replay = replay_protocol_assumption_witness(&native_replay, witness)
        .expect("the TSO fairness witness replays");
    assert!(matches!(
        replay,
        ProtocolAssumptionReplaySettlement::Reproduced
    ));

    // FR-145-AC-7: a changed identity settles inconclusive. Dropping the
    // selected member of the writer flush, which has members on the loop,
    // must not replay.
    let mut forged = witness.clone();
    let writer_flush = forged
        .identities
        .iter_mut()
        .find(|identity| {
            identity.side == fsl_replay::AssumptionSide::Specification
                && identity.origin == fsl_replay::AssumptionOrigin::Memory
                && matches!(identity.target, fsl_replay::AssumptionTarget::Protocol(ref fairness)
                    if matches!(fairness.target(), fsl_eval::simulation::protocol::ProtocolTarget::MemoryStep {
                        step: "flush", branch, ..
                    } if branch == "writer"))
                && identity.selected.is_some()
        })
        .expect("the writer flush identity selects a thread");
    writer_flush.selected = None;
    assert!(matches!(
        replay_protocol_assumption_witness(&native_replay, &forged)
            .expect("the forged witness replays"),
        ProtocolAssumptionReplaySettlement::Inconclusive(_)
    ));
    let mut forged = witness.clone();
    forged
        .identities
        .iter_mut()
        .filter(|identity| identity.side == fsl_replay::AssumptionSide::Implementation)
        .for_each(|identity| {
            identity.granularity = filament_semantic_value::fairness::FairnessGranularity::Each;
            identity.selected = None;
        });
    assert!(matches!(
        replay_protocol_assumption_witness(&native_replay, &forged)
            .expect("the forged witness replays"),
        ProtocolAssumptionReplaySettlement::Inconclusive(_)
    ));
}

/// The product over `CasTwice` whose concrete `commitA` precondition reads
/// `unknown_at_one` at the counter, with weak fairness assumed on `commitA`.
fn unknown_fairness_outcome(unknown_at_one: &str) -> (World, fsl_replay::SafetyOutcome) {
    let source = cas_twice(false, false)
        .replace(
            "profile p = \"filament.protocol.finite-global/v1\";",
            &format!("profile p = \"filament.protocol.finite-global/v1\";\n{unknown_at_one}"),
        )
        .replace(
            "protocol Twice",
            "pre UnknownCommit using v on Impl::Counter::commitA { unknown_at_one(self.value) }\nprotocol Twice",
        )
        .replace(
            "step Impl::Counter::commitB -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitB -> Spec::Counter::inc(self);\nassume fair weak whole Impl::Counter::commitA;",
        );
    let world = World::with_internals_mode(
        Variant {
            kernel: true,
            peek: false,
            intended_terminal: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
        CheckMode::Kernel,
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    (world, outcome.safety)
}

/// FR-148-AC-12 (TC-553): a refused precondition on an identified
/// concrete fairness class (`convert<Int[0, 1]>(3 * n)` is refused at
/// `n` 1, not undefined, ADR-018 UE-6) carries a finite paired prefix and
/// remains an inconclusive relation result rather than a proof or a failure.
#[trace("TC-553", "FR-148-AC-12", "FR-144-AC-10")]
#[test]
fn an_undetermined_assumption_predicate_has_a_typed_finite_witness() {
    let (world, safety) = unknown_fairness_outcome(
        "function unknown_at_one using v(n: Int[0, 2]): Boolean pure { convert<Int[0, 1]>(3 * n) >= 0 }",
    );
    let SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(witness),
        ..
    } = &safety
    else {
        panic!(
            "an unknown fairness predicate cannot prove refinement: {:?}",
            safety
        );
    };
    assert_eq!(
        witness.reason,
        fsl_replay::ProtocolAssumptionReason::RelationUndetermined
    );
    assert!(witness.path.loop_entry.is_none());
    assert!(witness.undecided_locus.is_some());
    assert!(matches!(
        replay_protocol_assumption_witness(
            &replay_request(&world, &filament_exact::Cancel::new()),
            witness
        )
        .expect("typed assumption witness replay runs"),
        ProtocolAssumptionReplaySettlement::Reproduced
    ));
    let mut stale = witness.as_ref().clone();
    stale.path.protocol_initial = vec![0];
    assert!(matches!(
        replay_protocol_assumption_witness(
            &replay_request(&world, &filament_exact::Cancel::new()),
            &stale
        )
        .expect("a stale assumption witness settles by parity"),
        ProtocolAssumptionReplaySettlement::Inconclusive(_)
    ));
    let mut stale_locus = witness.as_ref().clone();
    stale_locus.undecided_locus = Some("forged-contract-undetermined-locus".to_owned());
    assert!(matches!(
        replay_protocol_assumption_witness(
            &replay_request(&world, &filament_exact::Cancel::new()),
            &stale_locus
        )
        .expect("a stale undecided locus settles by parity"),
        ProtocolAssumptionReplaySettlement::Inconclusive(_)
    ));
    let replay_cancel = Cancel::new();
    let mut replay = replay_request(&world, &replay_cancel);
    let mut stale_safety = copied_assumption_safety(&safety);
    let settled =
        settle_refinement_safety_with_assumption_replay(safety, &replay, &mut output_admission())
            .expect("the fixture native construction succeeds");
    assert_eq!(settled.label(), fsl_replay::ResultLabel::Inconclusive);
    assert_eq!(settled.basis(), SettlementBasis::Unsettled);
    assert!(matches!(
        settled.value(),
        TerminalValue::Inconclusive(
            fsl_replay::InconclusiveCause::ProtocolAssumptionNotEstablished(ref settled_witness)
        ) if settled_witness.reason == fsl_replay::ProtocolAssumptionReason::RelationUndetermined
    ));

    let SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(stale_witness),
        ..
    } = &mut stale_safety
    else {
        unreachable!("the engine returned an undecided assumption witness")
    };
    stale_witness.path.protocol_initial = vec![0];
    let parity = settle_refinement_safety_with_assumption_replay(
        stale_safety,
        &replay,
        &mut output_admission(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        parity.value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::ReplayParity(_))
    ));

    let mut limited = ModelCheckLimits::default();
    limited.limits.max_transitions = 1;
    let limited_outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: limited,
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the limited subject is admitted");
    replay.limits = limited;
    let incomplete = settle_refinement_safety_with_assumption_replay(
        limited_outcome.safety,
        &replay,
        &mut output_admission(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        incomplete.value(),
        TerminalValue::Incomplete(fsl_replay::IncompleteCause::LimitReached {
            limit: fsl_replay::ModelCheckLimit::MaxTransitions,
            value: 1,
            ..
        })
    ));
}

/// FR-142-AC-9 (TC-554): the same product whose precondition has no value at
/// `n` 1 (`6 mod (1 - n)`, a zero divisor inside the checked body) is an
/// undefined evaluation at the clause, ADR-018 UE-6: the refinement is
/// refuted, not an unestablished assumption.
#[trace("TC-554", "FR-142-AC-9")]
#[test]
fn an_undefined_assumption_predicate_refutes_the_refinement() {
    let (_world, safety) = unknown_fairness_outcome(
        "function unknown_at_one using v(n: Int[0, 2]): Boolean pure { 6 mod (1 - n) >= 0 }",
    );
    let SafetyOutcome::Violated { counterexample, .. } = &safety else {
        panic!("an undefined precondition refutes: {safety:?}");
    };
    assert!(matches!(
        counterexample.refinement,
        Some(fsl_replay::RefinementFailure::UndefinedContract { ref clause, .. })
            if clause == "UnknownCommit"
    ));
}

/// FR-148-AC-12 (TC-553): a protocol operation whose checked contract is
/// undefined at a reachable paired state retains its required fairness
/// source and replays the same finite predicate witness.
#[trace("TC-553", "FR-148-AC-12")]
#[test]
fn an_undetermined_protocol_assumption_has_a_typed_finite_witness() {
    let source = cas_twice(false, false)
        .replace(
            "profile p = \"filament.protocol.finite-global/v1\";",
            "profile p = \"filament.protocol.finite-global/v1\";\n\
             function unknown_at_one using v(n: Int[0, 2]): Boolean pure { 6 mod (1 - n) >= 0 }",
        )
        .replace(
            "protocol Twice",
            "pre UnknownProtocol using v on Spec::Counter::inc { unknown_at_one(self.value) }\n\
             temporal Left using inf over (k: Spec::Counter) clock \"model-steps\" on origin { fair weak whole Spec::Counter::inc; eventually holds(k.value >= 0) }\n\
             protocol Twice",
        )
        .replace(
            "attempt a2 by w on Spec::Counter::inc contracts []",
            "attempt a2 by w on Spec::Counter::inc contracts [UnknownProtocol]",
        )
        .replace(
            "role w on Spec::Counter; scheduling adversarial;",
            "role w on Spec::Counter; requires temporal Left; scheduling adversarial;",
        )
        .replace("finish Done as (d: Boolean) { true };", "finish Done as (d: Boolean) { false };");
    let world = World::with_internals_mode(
        Variant {
            kernel: true,
            peek: false,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
        CheckMode::Kernel,
    );
    let initial = world.abstract_initial();
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![initial.clone()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    let SafetyOutcome::Undecided {
        cause: fsl_replay::SafetyUndecided::ProtocolAssumptionNotEstablished(witness),
        ..
    } = &outcome.safety
    else {
        panic!(
            "an unknown protocol predicate cannot prove refinement: {:?}",
            outcome.safety
        );
    };
    assert_eq!(
        witness.reason,
        fsl_replay::ProtocolAssumptionReason::RelationUndetermined
    );
    assert!(witness.path.loop_entry.is_none());
    assert!(witness
        .undecided_locus
        .as_deref()
        .is_some_and(|locus| locus.starts_with("ProtocolContractUndetermined:")));
    assert!(witness.identities.iter().any(|identity| {
        identity.side == fsl_replay::AssumptionSide::Specification
            && matches!(
                identity.target,
                fsl_replay::AssumptionTarget::RequiredTemporal { .. }
            )
    }));
    let native_replay_cancel = Cancel::new();
    let mut native_replay = replay_request(&world, &native_replay_cancel);
    native_replay.subject.abstract_initial = vec![initial].into();
    assert!(matches!(
        replay_protocol_assumption_witness(&native_replay, witness)
            .expect("typed protocol-side assumption witness replay runs"),
        ProtocolAssumptionReplaySettlement::Reproduced
    ));
}

fn assert_refuted_and_replayed(
    source: String,
    variant: Variant,
    refinement_name: &str,
    protocol_name: &str,
    expected_position: u64,
) {
    let (settled, _) = refuted_and_replayed_under(
        source,
        variant,
        refinement_name,
        protocol_name,
        expected_position,
        &fsl_replay::ModelCheckLimits::default(),
    );
    assert!(matches!(
        settled,
        RefinementTraceSettlement::Reproduced { .. }
    ));
}

/// The settlement of replaying the protocol refinement's counterexample under
/// `limits`, after checking that the run refutes it at `expected_position`,
/// with the protocol transitions the replay expanded.
fn refuted_and_replayed_with(
    source: String,
    variant: Variant,
    refinement_name: &str,
    expected_position: Option<u64>,
    internal: &[&str],
    limits: &fsl_replay::ModelCheckLimits,
    retained: Option<&fsl_foundation::budget::Budget>,
) -> (RefinementTraceSettlement, u64, u64) {
    let world = World::with_internals(
        variant,
        &source,
        serde_json::json!([{"refinement":refinement_name,"internal":internal}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    let SafetyOutcome::Violated { counterexample, .. } = outcome.safety else {
        panic!("protocol refinement is refuted: {:?}", outcome.safety);
    };
    if let Some(expected_position) = expected_position {
        assert!(matches!(
            counterexample.refinement,
            Some(fsl_replay::RefinementFailure::NoAbstractMatch { position }) if position == expected_position
        ));
    }
    let checked = retained.map_or(0, |budget| {
        budget
            .consumed(fsl_foundation::Setting::AnalysisRetainedBytes)
            .expect("analysis.retained_bytes is a Budget row")
    });
    let native_replay_cancel = Cancel::new();
    let mut native_replay = replay_request(&world, &native_replay_cancel);
    native_replay.limits = *limits;
    native_replay.retained = retained;
    let (settled, transitions) =
        fsl_replay::replay_refinement_trace_accounted(&native_replay, &counterexample)
            .expect("counterexample replay runs");
    let (_, expanded) = transitions.expect("the checker opened a protocol subject");
    (settled, expanded, checked)
}

/// [`refuted_and_replayed_with`] under the default item allowance.
fn refuted_and_replayed_under(
    source: String,
    variant: Variant,
    refinement_name: &str,
    protocol_name: &str,
    expected_position: u64,
    limits: &fsl_replay::ModelCheckLimits,
) -> (RefinementTraceSettlement, u64) {
    let (settled, expanded, _) = refuted_and_replayed_with(
        source,
        variant,
        refinement_name,
        Some(expected_position),
        &[&format!("Spec::{protocol_name}::Done")],
        limits,
        None,
    );
    (settled, expanded)
}

/// FR-255-AC-28 (FR-255-AC-47): an item's `analysis.retained_bytes`
/// allowance is one allowance for the check and the replay of its
/// counterexample. Bounded one byte over what the check retained, the check
/// holds and the replay's protocol closure stops at that bound.
#[trace("FR-255-AC-28", "FR-255-AC-47")]
#[test]
fn an_item_retained_allowance_bounds_the_check_and_the_counterexample_replay() {
    use fsl_foundation::Setting;
    let item = |bound: Option<u64>| {
        let mut engines = fsl_analyze::analyze::EngineBounds::default();
        if let Some(bound) = bound {
            assert!(engines.set(Setting::AnalysisRetainedBytes, bound));
        }
        engines.item_budget(
            AnalyzeLimits::published(DeadlineSupply::Unbounded)
                .subject
                .meter,
            &Cancel::new(),
        )
    };
    let run = |budget: &fsl_foundation::budget::Budget| {
        refuted_and_replayed_with(
            cas_twice(false, true),
            Variant {
                peek: false,
                ..Variant::LOST_UPDATE
            },
            "CasTwice",
            None,
            &["Spec::Twice::Done", "Spec::Twice::a1"],
            &fsl_replay::ModelCheckLimits::default(),
            Some(budget),
        )
    };
    let measured = item(None);
    let (_, _, checked) = run(&measured);
    let total = measured
        .consumed(Setting::AnalysisRetainedBytes)
        .expect("analysis.retained_bytes is a Budget row");
    assert!(
        total > checked,
        "the replay's closure retains bytes after the check's {checked}: {total}"
    );
    // One byte over what the check retained: the check holds, and the
    // replay's first closure node stops at that bound.
    let bound = checked + 1;
    let (stopped, _, _) = run(&item(Some(bound)));
    let RefinementTraceSettlement::Stopped(reached) = stopped else {
        panic!("the replay stops at the item's allowance");
    };
    assert_eq!(
        reached,
        fsl_replay::ReachedLimit {
            limit: fsl_replay::ModelCheckLimit::AnalysisRetainedBytes,
            value: bound
        }
    );
}

/// FR-255-AC-30: a replay bounded to two protocol transitions stops at the
/// first closure that needs more, naming `max_transitions` and its value,
/// where the same replay at the default reproduces the counterexample.
#[trace("FR-255-AC-30")]
#[test]
fn a_replay_with_a_two_transition_allowance_stops_a_protocol_refinement_step() {
    let at = |transitions: usize| {
        let mut limits = fsl_replay::ModelCheckLimits::default();
        limits.limits.max_transitions = transitions;
        refuted_and_replayed_under(
            cas_twice(false, true),
            Variant {
                peek: false,
                ..Variant::LOST_UPDATE
            },
            "CasTwice",
            "Twice",
            4,
            &limits,
        )
    };
    let (stopped, expanded) = at(2);
    let RefinementTraceSettlement::Stopped(reached) = stopped else {
        panic!("two transitions stop the replay");
    };
    assert_eq!(
        reached,
        fsl_replay::ReachedLimit {
            limit: fsl_replay::ModelCheckLimit::MaxTransitions,
            value: 2
        }
    );
    assert_eq!(reached.limit.setting(), "model_check.max_transitions");
    // The closures expanded no third transition.
    assert!(expanded <= 2, "{expanded} transitions expanded");
    let (reproduced, needed) = at(usize::MAX);
    assert!(matches!(
        reproduced,
        RefinementTraceSettlement::Reproduced { .. }
    ));
    assert!(needed >= 3, "the check needs at least three: {needed}");
}

/// FR-148-AC-3 (TC-553): a lost update fails at the commit that leaves the
/// mapped value unchanged, and replay recomputes the protocol state set.
#[trace("TC-553", "FR-148-AC-3")]
#[test]
fn lost_update_protocol_counterexample_replays() {
    assert_refuted_and_replayed(
        cas_twice(false, true),
        Variant {
            peek: false,
            ..Variant::LOST_UPDATE
        },
        "CasTwice",
        "Twice",
        4,
    );
}

#[test]
#[trace(
    "TC-3245",
    "FR-126-AC-33",
    "FR-126-AC-34",
    "FR-126-AC-35",
    "FR-621-AC-37",
    "FR-148-AC-3"
)]
fn protocol_closure_shares_the_product_ledger_and_replays_the_same_failure() {
    use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};
    use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};
    use fsl_replay_base::model_check::spill::{inject_failure_once, Resident};
    let world = World::with_internals(
        Variant {
            peek: false,
            ..Variant::LOST_UPDATE
        },
        &cas_twice(false, true),
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let selected = FingerprintOptions {
        bits: FingerprintBits::Bits128,
        seed: FingerprintSeed::from_hex(&"27".repeat(32)).unwrap(),
    };
    let cancel = Cancel::new();
    let run = |fingerprint, spill_memory_ceiling_bytes| {
        let mut accounting = ItemAccounting::new(
            fsl_foundation::RequestIndex::new(0),
            AccountingSettlement::Result,
        );
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: u64::MAX,
                output_bytes: u64::MAX,
            },
        );
        let result = fsl_engine_explicit::model_check::check_refinement_with_accounting(
            RefinementCheckRequest {
                concrete_protocol_binding: None,
                fingerprint,
                spill_memory_ceiling_bytes,
                refinement: &world.refinement(),
                concrete: ModelSubject {
                    simulation: world.concrete_request(UNLIMITED),
                    proof_bounds: Vec::new(),
                },
                abstract_package: world.package(),
                abstract_initial: vec![world.abstract_initial()].into(),
                abstract_protocol_binding: Some(protocol_binding(&world)),
                max_depth: None,
                limits: ModelCheckLimits::default(),
                retained: None,
            },
            &cancel,
            &mut output_owner,
            &mut accounting,
        );
        let core = accounting.unwrap();
        assert_eq!(
            core.spill_memory_ceiling_bytes(),
            spill_memory_ceiling_bytes
        );
        (
            result.map(|outcome| outcome.safety),
            core.fingerprint().map(|fp| fp.key_inputs()),
        )
    };
    let minimum = Resident::minimum() + Resident::nested_index_bytes();
    let (denied, inputs) = run(Some(selected), Some(minimum - 1));
    assert!(matches!(denied.unwrap(), SafetyOutcome::Stopped {
        cause: fsl_replay::IncompleteCause::ResourceExhausted,
        limit: Some(fsl_replay::ReachedLimit {limit: fsl_replay::ModelCheckLimit::SpillMemoryBytes, value}), ..
    } if value == minimum - 1));
    assert_eq!(inputs, Some(0));
    let (
        Ok(SafetyOutcome::Violated {
            counterexample,
            stats,
        }),
        None,
    ) = run(None, None)
    else {
        panic!("lost update must refute without search options")
    };
    assert_eq!(
        counterexample.refinement,
        Some(fsl_replay::RefinementFailure::NoAbstractMatch { position: 4 })
    );
    for fp in [None, Some(selected)] {
        let mut expected = None;
        for spill in [None, Some(minimum), Some(minimum + 1), Some(1024)] {
            let (result, inputs) = run(fp, spill);
            let SafetyOutcome::Violated {
                counterexample: actual,
                stats: reached,
            } = result.unwrap()
            else {
                panic!("the first failed abstract match must be preserved")
            };
            assert_eq!(actual, counterexample);
            assert_eq!(reached, stats);
            assert_eq!(inputs.is_some(), fp.is_some());
            if let Some(inputs) = inputs {
                assert!(inputs > stats.product_edges);
                assert_eq!(*expected.get_or_insert(inputs), inputs);
            }
            assert!(matches!(
                replay_refinement_trace(&replay_request(&world, &cancel), &actual).unwrap(),
                RefinementTraceSettlement::Reproduced { .. }
            ));
        }
    }
    // The exact initial-root index takes the first seen-set write before
    // the abstract closure or product can contribute fingerprint inputs.
    inject_failure_once("seen-set", "write");
    let (result, inputs) = run(Some(selected), Some(minimum));
    assert!(matches!(result, Err(ModelCheckRefusal::SpillStorage(error))
            if error.store == "seen-set" && error.operation == "write"));
    assert_eq!(inputs, Some(0));
}

#[test]
#[trace("FR-630-AC-14", "FSpec-FR-379-AC-15")]
fn changed_protocol_refinement_failure_kind_and_position_are_actual_replay_parity() {
    let world = World::with_internals(
        Variant {
            peek: false,
            ..Variant::LOST_UPDATE
        },
        &cas_twice(false, true),
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("actual native protocol refinement");
    let SafetyOutcome::Violated { counterexample, .. } = outcome.safety else {
        panic!("the independent lost-update case is refuted");
    };
    assert_eq!(
        counterexample.refinement,
        Some(fsl_replay::RefinementFailure::NoAbstractMatch { position: 4 })
    );
    let cancel = Cancel::new();
    let request = replay_request(&world, &cancel);
    assert!(matches!(
        replay_refinement_trace(&request, &counterexample).unwrap(),
        RefinementTraceSettlement::Reproduced { .. }
    ));
    for failure in [
        fsl_replay::RefinementFailure::NoAbstractMatch { position: 3 },
        fsl_replay::RefinementFailure::StutterChanged { position: 4 },
    ] {
        let mut changed = counterexample.clone();
        changed.refinement = Some(failure);
        let settled = replay_refinement_trace(&request, &changed)
            .expect("actual replay reaches the disagreement");
        assert!(
            matches!(settled, RefinementTraceSettlement::Inconclusive(_)),
            "{settled:?}"
        );
        let output =
            fsl_replay::outcome::RefinementReplayOutput::from_settlement("CasTwice", &settled)
                .unwrap();
        output
            .validate_shape()
            .expect("the original replay cause has closed syntax");
        assert!(
            matches!(output, fsl_replay::outcome::RefinementReplayOutput::Inconclusive {target,..} if target.refinement == "CasTwice")
        );
    }
}

/// FR-148-AC-4 (TC-553): the second commit has no successor in `Once` and
/// its protocol counterexample replays.
#[trace("TC-553", "FR-148-AC-4")]
#[test]
fn a_second_commit_against_once_replays() {
    assert_refuted_and_replayed(
        cas_once(),
        Variant {
            peek: false,
            ..Variant::CAS
        },
        "CasOnce",
        "Once",
        4,
    );
}

/// FR-148-AC-5 and FR-899-AC-10 (TC-552/TC-553): the mapped concrete `peek`
/// loop diverges while every protocol candidate at the initial product state
/// enables `Twice::a1`; the liveness half does not run after safety refutes.
#[trace("TC-553", "FR-148-AC-5")]
#[trace("TC-552", "FR-899-AC-10", "FR-145-AC-10", "FR-145-AC-11")]
#[test]
fn a_stuttering_peek_loop_is_protocol_observable_divergence() {
    let source = cas_twice(true, false).replace(
        "step Impl::Counter::retryB -> stutter;",
        "step Impl::Counter::retryB -> stutter;\nensure fair weak Spec::Counter::inc;",
    );
    let world = World::with_internals(
        Variant {
            peek: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    assert!(outcome.liveness.is_none());
    let SafetyOutcome::Violated { counterexample, .. } = outcome.safety else {
        panic!(
            "observable protocol divergence refutes the refinement: {:?}",
            outcome.safety
        );
    };
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(|step| step
                .transition
                .application()
                .expect("model step")
                .operation())
            .collect::<Vec<_>>(),
        [operation_identity_text(&key(crate::refinement_fixture::CAS, "Counter/peek")).unwrap()]
    );
    assert_eq!(
        counterexample.lasso,
        Some(fsl_replay::Lasso {
            entry: 0,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        })
    );
    assert!(matches!(
        counterexample.refinement,
        Some(fsl_replay::RefinementFailure::Divergence {
            constraint: None,
            protocol_class: Some(ref class),
        }) if class == "Twice::a1"
    ));
    assert!(matches!(
        replay_refinement_trace(
            &replay_request(&world, &filament_exact::Cancel::new()),
            &counterexample,
        )
        .expect("protocol divergence replay runs"),
        RefinementTraceSettlement::Reproduced { failure, .. } if Some(&failure) == counterexample.refinement.as_ref()
    ));
    let inc = world
        .refinement()
        .facts()
        .abstract_operation_fairness()
        .next()
        .expect("inc")
        .clone();
    for (class, constraint) in [("Twice::a2", None), ("Twice::a1", Some(inc))] {
        let mut edited = counterexample.clone();
        edited.refinement = Some(fsl_replay::RefinementFailure::Divergence {
            constraint,
            protocol_class: Some(class.to_owned()),
        });
        let settlement = replay_refinement_trace(&replay_request(&world, &Cancel::new()), &edited)
            .expect("edited divergence replays");
        assert!(
            matches!(&settlement, RefinementTraceSettlement::Inconclusive(fsl_replay::DisagreementCause::Failure { expected, recomputed })
            if Some(&expected.failure) == edited.refinement.as_ref() && Some(&recomputed.failure) == counterexample.refinement.as_ref()
            && expected.evaluation.is_none() && recomputed.evaluation.is_none()),
            "{settlement:?}"
        );
    }
}

/// FR-148-AC-11 (TC-553): a stable concrete terminal state cannot refuse a
/// visible event enabled by every stable protocol candidate; replay checks
/// the relation at the endpoint after all incoming step rules pass.
#[trace("TC-553", "FR-148-AC-11", "FR-145-AC-10")]
#[test]
fn a_terminal_refusal_of_a_protocol_event_replays() {
    let source = cas_twice(false, false).replace(
        "attempt a2 by w on Spec::Counter::inc contracts [] as (r2: Spec::Counter) { true };",
        "attempt a2 by w on Spec::Counter::inc contracts [] as (r2: Spec::Counter) { true };\n\
         event ack by w as (worked: Boolean) { true };",
    );
    let world = World::with_internals(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    let SafetyOutcome::Violated { counterexample, .. } = outcome.safety else {
        panic!(
            "terminal refusal violates the protocol relation: {:?}",
            outcome.safety
        );
    };
    assert!(
        matches!(
            counterexample.refinement,
            Some(fsl_replay::RefinementFailure::RefusalNotPermitted {
                position: 6,
                label: fsl_replay::ObservationLabel { ref step, .. },
            }) if step.contains("ack")
        ),
        "unexpected failure: {:?}; prefix {:?}",
        counterexample.refinement,
        counterexample.prefix
    );
    assert!(matches!(
        replay_refinement_trace(
            &replay_request(&world, &filament_exact::Cancel::new()),
            &counterexample,
        )
        .expect("counterexample replay runs"),
        RefinementTraceSettlement::Reproduced {
            failure: fsl_replay::RefinementFailure::RefusalNotPermitted { .. },
            ..
        }
    ));
    // Either Boolean is a qualifying refusal. Replaying the other one
    // must preserve the recorded label even when it sorts second.
    let mut alternate = counterexample.as_ref().clone();
    let Some(fsl_replay::RefinementFailure::RefusalNotPermitted { label, .. }) =
        alternate.refinement.as_mut()
    else {
        panic!("the event refusal carries its binding")
    };
    let field = &mut label.binder[0].value;
    let flag = field["value"].as_bool().expect("Boolean event binding");
    field["value"] = serde_json::json!(!flag);
    assert!(matches!(
        replay_refinement_trace(
            &replay_request(&world, &filament_exact::Cancel::new()),
            &alternate,
        ).expect("the second qualifying label replays"),
        RefinementTraceSettlement::Reproduced { failure, .. }
            if Some(&failure) == alternate.refinement.as_ref()
    ));
    let mut wrong_label = counterexample.as_ref().clone();
    if let Some(fsl_replay::RefinementFailure::RefusalNotPermitted { label, .. }) =
        wrong_label.refinement.as_mut()
    {
        label.step.push_str("/forged");
    }
    assert!(matches!(
        replay_refinement_trace(
            &replay_request(&world, &filament_exact::Cancel::new()),
            &wrong_label,
        )
        .expect("wrong refusal label replay runs"),
        RefinementTraceSettlement::Inconclusive(fsl_replay::DisagreementCause::Failure { expected, recomputed })
            if Some(&expected.failure) == wrong_label.refinement.as_ref() && Some(&recomputed.failure) == counterexample.refinement.as_ref()
    ));
    let mut wrong_position = counterexample.as_ref().clone();
    if let Some(fsl_replay::RefinementFailure::RefusalNotPermitted { position, .. }) =
        wrong_position.refinement.as_mut()
    {
        *position = position.saturating_add(1);
    }
    assert!(matches!(
        replay_refinement_trace(
            &replay_request(&world, &filament_exact::Cancel::new()),
            &wrong_position,
        )
        .expect("wrong refusal position replay runs"),
        RefinementTraceSettlement::Inconclusive(fsl_replay::DisagreementCause::Failure { expected, recomputed })
            if Some(&expected.failure) == wrong_position.refinement.as_ref() && Some(&recomputed.failure) == counterexample.refinement.as_ref()
    ));
}

/// FR-148-AC-11 (TC-553): a refusal is permitted if any stable protocol
/// candidate refuses the label, even when another stable candidate offers it.
#[trace("TC-553", "FR-148-AC-11")]
#[test]
fn a_refusal_is_permitted_when_one_stable_protocol_candidate_refuses() {
    let source = cas_twice(false, false)
        .replace(
            "run sequence Main {\n\
         attempt a1 by w on Spec::Counter::inc contracts [] as (r1: Spec::Counter) { true };\n\
         attempt a2 by w on Spec::Counter::inc contracts [] as (r2: Spec::Counter) { true };\n\
         }\n\
         finish Done as (d: Boolean) { true };",
            "run sequence Main {\n\
         event Seed by w as (f: Boolean) { true };\n\
         choice Pick by w visible (f) { case offers when { f } sequence Offers { event ack by w as (worked: Boolean) { true }; } case refuses when { not f } sequence Refuses { } }\n\
         }\n\
         finish Done as (d: Boolean) { false };",
        );
    let world = World::with_internals(
        Variant {
            concrete_value: 0,
            disable_begin: true,
            peek: false,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Seed", "Spec::Twice::Done"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    assert!(
        matches!(outcome.safety, SafetyOutcome::HoldsUncertified { .. }),
        "the refusing stable candidate permits the concrete refusal: {:?}",
        outcome.safety
    );
}

/// FR-148-AC-11 (TC-553): an incoming step-rule failure at the refusal
/// candidate state takes precedence over the endpoint refusal check.
#[trace("TC-553", "FR-148-AC-11")]
#[test]
fn an_incoming_step_rule_failure_precedes_refusal_at_the_same_state() {
    let source = cas_twice(false, false)
        .replace(
            "attempt a1 by w on Spec::Counter::inc contracts [] as (r1: Spec::Counter) { true };",
            "attempt a2 by w on Spec::Counter::inc contracts [] as (r2: Spec::Counter) { true };\n\
             event ack by w as (worked: Boolean) { true };",
        )
        .replace(
            "attempt a2 by w on Spec::Counter::inc contracts [] as (r2: Spec::Counter) { true };",
            "",
        )
        .replace(
            "step Impl::Counter::commitB -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitB -> stutter;",
        );
    let world = World::with_internals(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the protocol product admits");
    let SafetyOutcome::Violated { counterexample, .. } = outcome.safety else {
        panic!(
            "the invalid incoming step must fail before refusal: {:?}",
            outcome.safety
        );
    };
    assert!(
        matches!(
            counterexample.refinement,
            Some(fsl_replay::RefinementFailure::NoAbstractMatch { position: 2 })
        ),
        "step-rule failure must take precedence over refusal: {:?}",
        counterexample.refinement
    );
}

/// FR-148-AC-11 (TC-553): a terminal protocol state marked intended cannot
/// match a concrete deadlock whose model declares no intended terminal.
#[trace("TC-553", "FR-148-AC-11", "FR-145-AC-10")]
#[test]
fn an_intended_protocol_terminal_mismatch_replays() {
    let source = cas_twice(false, true)
        .replace(
            "attempt a1 by w on Spec::Counter::inc contracts [] as (r1: Spec::Counter) { true };\n",
            "",
        )
        .replace(
            "attempt a2 by w on Spec::Counter::inc contracts [] as (r2: Spec::Counter) { true };\n",
            "",
        )
        .replace(
            "role w on Spec::Counter;",
            "role w on Spec::Counter;\nterminal any;",
        );
    let world = World::with_internals(
        Variant {
            concrete_value: 2,
            lost_update: true,
            disable_begin: true,
            peek: false,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let initial = world.abstract_initial_two();
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![initial.clone()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    let SafetyOutcome::Violated { counterexample, .. } = outcome.safety else {
        panic!(
            "terminal success mismatch violates the protocol relation: {:?}",
            outcome.safety
        );
    };
    assert!(
        matches!(
            counterexample.refinement,
            Some(fsl_replay::RefinementFailure::TerminalSuccessMismatch {
                position: 0,
                direction: fsl_replay::TerminalSuccessDirection::AbstractOnly,
            })
        ),
        "unexpected failure: {:?}; prefix {:?}",
        counterexample.refinement,
        counterexample.prefix
    );
    let native_replay_cancel = Cancel::new();
    let mut native_replay = replay_request(&world, &native_replay_cancel);
    native_replay.subject.abstract_initial = vec![initial].into();
    assert!(matches!(
        replay_refinement_trace(&native_replay, &counterexample,)
            .expect("counterexample replay runs"),
        RefinementTraceSettlement::Reproduced {
            failure: fsl_replay::RefinementFailure::TerminalSuccessMismatch { .. },
            ..
        }
    ));
    let mut wrong_position = counterexample.as_ref().clone();
    if let Some(fsl_replay::RefinementFailure::TerminalSuccessMismatch { position, .. }) =
        wrong_position.refinement.as_mut()
    {
        *position = 1;
    }
    assert!(matches!(
        replay_refinement_trace(&native_replay, &wrong_position,)
            .expect("wrong terminal position replay runs"),
        RefinementTraceSettlement::Inconclusive(fsl_replay::DisagreementCause::Failure { expected, recomputed })
            if Some(&expected.failure) == wrong_position.refinement.as_ref() && Some(&recomputed.failure) == counterexample.refinement.as_ref()
    ));
    let mut wrong_direction = counterexample.as_ref().clone();
    if let Some(fsl_replay::RefinementFailure::TerminalSuccessMismatch { direction, .. }) =
        wrong_direction.refinement.as_mut()
    {
        *direction = fsl_replay::TerminalSuccessDirection::ConcreteOnly;
    }
    assert!(matches!(
        replay_refinement_trace(&native_replay, &wrong_direction,)
            .expect("wrong terminal direction replay runs"),
        RefinementTraceSettlement::Inconclusive(fsl_replay::DisagreementCause::Failure { expected, recomputed })
            if Some(&expected.failure) == wrong_direction.refinement.as_ref() && Some(&recomputed.failure) == counterexample.refinement.as_ref()
    ));
}

/// FR-148-AC-11 (TC-553): intended concrete terminal success cannot be paired
/// with a protocol terminal state whose checked terminal predicate is false.
#[trace("TC-553", "FR-148-AC-11")]
#[test]
fn a_concrete_terminal_success_mismatch_replays() {
    let source = cas_twice(false, true)
        .replace(
            "attempt a1 by w on Spec::Counter::inc contracts [] as (r1: Spec::Counter) { true };\n",
            "",
        )
        .replace(
            "attempt a2 by w on Spec::Counter::inc contracts [] as (r2: Spec::Counter) { true };\n",
            "",
        )
        .replace(
            "role w on Spec::Counter;",
            "role w on Spec::Counter;\nterminal when { c.value = 0 };",
        )
        .replace(
            "finish Done as (d: Boolean) { true };",
            "finish Done as (d: Boolean) { false };",
        );
    let world = World::with_internals(
        Variant {
            concrete_value: 2,
            lost_update: true,
            disable_begin: true,
            intended_terminal: true,
            peek: false,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":[]}]),
    );
    let initial = world.abstract_initial_two();
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![initial.clone()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    let SafetyOutcome::Violated { counterexample, .. } = outcome.safety else {
        panic!(
            "terminal success mismatch violates the protocol relation: {:?}",
            outcome.safety
        );
    };
    assert!(matches!(
        counterexample.refinement,
        Some(fsl_replay::RefinementFailure::TerminalSuccessMismatch {
            position: 0,
            direction: fsl_replay::TerminalSuccessDirection::ConcreteOnly,
        })
    ));
    let native_replay_cancel = Cancel::new();
    let mut native_replay = replay_request(&world, &native_replay_cancel);
    native_replay.subject.abstract_initial = vec![initial].into();
    assert!(matches!(
        replay_refinement_trace(&native_replay, &counterexample,)
            .expect("counterexample replay runs"),
        RefinementTraceSettlement::Reproduced {
            failure: fsl_replay::RefinementFailure::TerminalSuccessMismatch { .. },
            ..
        }
    ));
}

/// FR-148-AC-11 (TC-553): model-abstract refinements do not produce protocol
/// refusal or terminal-success failures.
#[trace("TC-553", "FR-148-AC-11")]
#[test]
fn model_abstract_refinements_exclude_protocol_refusal_and_terminal_failures() {
    let world = World::with(
        Variant {
            concrete_value: 1,
            ..Variant::CAS
        },
        &cas_refines_counter(),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: None,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the model-abstract refinement subject is admitted");
    assert!(matches!(
        outcome.safety,
        SafetyOutcome::Violated {
            counterexample,
            ..
        } if matches!(
            counterexample.refinement,
            Some(fsl_replay::RefinementFailure::InitialNotAbstract { .. })
        )
    ));
}

/// FR-148-AC-1 (TC-553): roots and visible operation steps track protocol
/// control together with the mapped model state; `Done` closes internally.
#[trace("TC-553", "FR-148-AC-1")]
#[test]
fn check_initial_and_steps_retain_protocol_control_candidates() {
    let source = cas_twice(false, false);
    let world = World::with_internals(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let systems = open_protocol_systems(
        &world.refinement(),
        &world.concrete_request(UNLIMITED),
        world.package(),
        vec![world.abstract_initial()],
        protocol_binding(&world).over,
        &[],
    )
    .expect("the admitted abstract protocol subject opens");
    let protocol = systems.abstract_protocol.as_ref().unwrap();
    let concrete_initial = systems
        .concrete
        .initial_states()
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let initial = check_protocol_initial(
        &world.refinement(),
        &systems.concrete,
        &systems.abstract_system,
        protocol,
        0,
        concrete_initial.state(),
    )
    .expect("initial states settle");
    let StepVerdict::Passes {
        post: mut position, ..
    } = initial.verdict
    else {
        panic!(
            "the initial state maps to the protocol root: {:?}",
            initial.verdict
        );
    };
    assert_eq!(position.abstract_protocol_states.len(), 1);
    assert_eq!(counter_value(&position.abstract_states[0]), 0);
    assert_eq!(
        fsl_replay::refinement::protocol_successors(
            protocol,
            &position.abstract_protocol_states[0]
        )
        .unwrap()
        .successors[0]
            .0
            .node(),
        Some("Main/a1")
    );

    let apply = |position: &RefinementPosition,
                 concrete_state: &fsl_eval::simulation::model::ModelSimState,
                 name: &str,
                 step_index: u64| {
        let transition = operation_identity_text(&key(
            crate::refinement_fixture::CAS,
            &format!("Counter/{name}"),
        ))
        .expect("the concrete operation identity");
        let expansion = systems.concrete.successors(concrete_state).unwrap();
        let (transition, post_state) = expansion
            .successors
            .into_iter()
            .find(|(identity, _)| identity.operation() == transition)
            .unwrap_or_else(|| panic!("the concrete step {name} is enabled"));
        let result = check_protocol_step(
            &world.refinement(),
            &systems.concrete,
            &systems.abstract_system,
            protocol,
            position,
            &ConcreteStep {
                position: step_index,
                transition: Some(&fsl_replay::ConcreteTransition::Model(transition.clone())),
                post: &post_state,
            },
        );
        let StepVerdict::Passes { post, .. } = result.verdict else {
            panic!(
                "{name} passes against the abstract protocol: {:?}",
                result.verdict
            );
        };
        (post, post_state)
    };
    let (next, concrete_state) = apply(&position, &concrete_initial, "beginA", 1);
    position = next;
    let (next, concrete_state) = apply(&position, &concrete_state, "commitA", 2);
    position = next;
    assert_eq!(counter_value(&position.abstract_states[0]), 1);
    assert_eq!(position.abstract_protocol_states.len(), 1);
    assert_eq!(
        fsl_replay::refinement::protocol_successors(
            protocol,
            &position.abstract_protocol_states[0]
        )
        .unwrap()
        .successors[0]
            .0
            .node(),
        Some("Main/a2")
    );
    let (next, concrete_state) = apply(&position, &concrete_state, "beginB", 3);
    position = next;
    let (next, _concrete_state) = apply(&position, &concrete_state, "commitB", 4);
    position = next;
    assert_eq!(counter_value(&position.abstract_states[0]), 2);
    assert!(position.abstract_protocol_states.iter().any(|state| {
        fsl_replay::refinement::protocol_successors(protocol, state)
            .unwrap()
            .successors
            .is_empty()
    }));
}

/// FR-148-AC-1 (TC-553): `any` admits the union of internal stutter and visible
/// protocol matches; this `commitA` takes the visible `a1` branch.
#[trace("TC-553", "FR-148-AC-1")]
#[test]
fn an_any_row_can_take_a_visible_protocol_transition() {
    let source = cas_twice(false, false).replace(
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitA -> any;",
    );
    let world = World::with_internals(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let systems = open_protocol_systems(
        &world.refinement(),
        &world.concrete_request(UNLIMITED),
        world.package(),
        vec![world.abstract_initial()],
        protocol_binding(&world).over,
        &[],
    )
    .expect("the admitted abstract protocol subject opens");
    let protocol = systems.abstract_protocol.as_ref().unwrap();
    let initial_state = systems
        .concrete
        .initial_states()
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let initial = check_protocol_initial(
        &world.refinement(),
        &systems.concrete,
        &systems.abstract_system,
        protocol,
        0,
        initial_state.state(),
    )
    .expect("initial states settle");
    let StepVerdict::Passes { post: position, .. } = initial.verdict else {
        panic!("the root maps: {:?}", initial.verdict);
    };
    let apply = |position: &RefinementPosition,
                 concrete_state: &fsl_eval::simulation::model::ModelSimState,
                 name: &str,
                 step_index: u64| {
        let operation = operation_identity_text(&key(
            crate::refinement_fixture::CAS,
            &format!("Counter/{name}"),
        ))
        .expect("the concrete operation identity");
        let (transition, post_state) = systems
            .concrete
            .successors(concrete_state)
            .unwrap()
            .successors
            .into_iter()
            .find(|(step, _)| step.operation() == operation)
            .unwrap_or_else(|| panic!("{name} is enabled"));
        let result = check_protocol_step(
            &world.refinement(),
            &systems.concrete,
            &systems.abstract_system,
            protocol,
            position,
            &ConcreteStep {
                position: step_index,
                transition: Some(&fsl_replay::ConcreteTransition::Model(transition.clone())),
                post: &post_state,
            },
        );
        let StepVerdict::Passes { post, taken } = result.verdict else {
            panic!("{name} passes: {:?}", result.verdict);
        };
        (post, post_state, taken)
    };
    let (position, concrete_state, _) = apply(&position, &initial_state, "beginA", 1);
    let (post, _concrete_state, taken) = apply(&position, &concrete_state, "commitA", 2);
    let transitions: Vec<_> = match &*taken {
        fsl_replay::Taken::Protocol(transitions) => transitions.clone(),
        fsl_replay::Taken::ProtocolTraces(paths) => paths
            .iter()
            .flat_map(|path| path.transitions.iter().cloned())
            .collect(),
        fsl_replay::Taken::ProtocolPathRefs(paths) => paths
            .iter()
            .flat_map(|path| path.to_trace().transitions)
            .collect(),
        other => panic!("any selects a visible protocol transition: {other:?}"),
    };
    assert!(transitions
        .iter()
        .any(|transition| transition.node() == Some("Main/a1")));
    assert_eq!(counter_value(&post.abstract_states[0]), 1);
}

/// FR-148-AC-1 (TC-553): a node row compares its expression with the
/// attempt's typed receiver binder before accepting the protocol node.
#[trace("TC-553", "FR-148-AC-1")]
#[test]
fn a_node_row_matches_the_attempt_identity_and_binder() {
    let source =
        cas_twice(false, false).replace("Spec::Counter::inc(self)", "node Spec::Twice::a1(self)");
    let world = World::with_internals(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let systems = open_protocol_systems(
        &world.refinement(),
        &world.concrete_request(UNLIMITED),
        world.package(),
        vec![world.abstract_initial()],
        protocol_binding(&world).over,
        &[],
    )
    .expect("the admitted abstract protocol subject opens");
    let protocol = systems.abstract_protocol.as_ref().unwrap();
    let initial_state = systems
        .concrete
        .initial_states()
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let initial = check_protocol_initial(
        &world.refinement(),
        &systems.concrete,
        &systems.abstract_system,
        protocol,
        0,
        initial_state.state(),
    )
    .expect("initial states settle");
    let StepVerdict::Passes { post: position, .. } = initial.verdict else {
        panic!("the root maps: {:?}", initial.verdict);
    };
    let apply = |position: &RefinementPosition,
                 concrete_state: &fsl_eval::simulation::model::ModelSimState,
                 name: &str,
                 step_index: u64| {
        let operation = operation_identity_text(&key(
            crate::refinement_fixture::CAS,
            &format!("Counter/{name}"),
        ))
        .expect("the concrete operation identity");
        let (transition, post_state) = systems
            .concrete
            .successors(concrete_state)
            .unwrap()
            .successors
            .into_iter()
            .find(|(step, _)| step.operation() == operation)
            .unwrap_or_else(|| panic!("{name} is enabled"));
        let result = check_protocol_step(
            &world.refinement(),
            &systems.concrete,
            &systems.abstract_system,
            protocol,
            position,
            &ConcreteStep {
                position: step_index,
                transition: Some(&fsl_replay::ConcreteTransition::Model(transition.clone())),
                post: &post_state,
            },
        );
        let StepVerdict::Passes { post, taken } = result.verdict else {
            panic!("{name} passes the protocol node row: {:?}", result.verdict);
        };
        (post, post_state, taken)
    };
    let (position, concrete_state, _) = apply(&position, &initial_state, "beginA", 1);
    let (post, _, taken) = apply(&position, &concrete_state, "commitA", 2);
    assert!(matches!(
        *taken,
        fsl_replay::Taken::Protocol(_)
            | fsl_replay::Taken::ProtocolTraces(_)
            | fsl_replay::Taken::ProtocolPathRefs(_)
    ));
    assert_eq!(counter_value(&post.abstract_states[0]), 1);
}

/// The verdict of the `put` step through the protocol node row `E(self.ring)`
/// whose node field `r` is declared `Reference<declared>`, over the `twin`
/// models with the object rows in the order `cell_first` says.
fn node_row_verdict(
    declared: &str,
    cell_first: bool,
) -> (StepVerdict, Option<filament_exact::EffectiveId>) {
    let protocol = format!(
        "profile p = \"filament.protocol.finite-global/v1\";\n\
        protocol P using p over (q: Q::Queue) on origin {{\n\
        role w on Q::Queue; scheduling adversarial;\n\
        run sequence Main {{\n\
        event E by w as (r: {declared}) {{ true }};\n\
        }}\n\
        finish Done as (d: Boolean) {{ true }};\n\
        }}\n"
    );
    // The `Queue` row leaves `items` hidden, so the `put` step changes no
    // visible state and the protocol event can be its node.
    let queue = "object Q::Queue from R::Ring { twin = self; }";
    let cell = "object Q::Cell from R::Ring { value = self.head; }";
    let (first, second) = if cell_first {
        (cell, queue)
    } else {
        (queue, cell)
    };
    let refinement = format!(
        "invariant Anything using v on R::Ring at current {{ true }}\n\
         refinement RingIsQueue using inf abstract Q::P concrete R {{\n\
         population Q::queues from R::rings;\n\
         population Q::cells from R::rings;\n\
          {first}\n{second}\n\
         step R::Slot::put -> node Q::P::E(self.ring);\n\
         step R::Slot::take -> stutter;\n\
         }}"
    );
    let source = format!("{protocol}{refinement}");
    let world = RingWorld::with(
        RingVariant {
            twin: true,
            ..RingVariant::default()
        },
        &source,
    );
    let over = fsl_eval::model_subject::ModelInstance {
        population: ring_key(RING_QUEUE, "queues"),
        key: "r".to_owned(),
    };
    let systems = open_protocol_systems(
        &world.refinement(),
        &world.concrete_request(RING_UNLIMITED),
        world.package(),
        vec![world.abstract_initial()],
        over,
        &[],
    )
    .expect("the admitted protocol subject opens");
    let protocol = systems
        .abstract_protocol
        .as_ref()
        .expect("the abstract protocol opens");
    let initial_state = systems
        .concrete
        .initial_states()
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let initial = check_protocol_initial(
        &world.refinement(),
        &systems.concrete,
        &systems.abstract_system,
        protocol,
        0,
        initial_state.state(),
    )
    .expect("initial states settle");
    let StepVerdict::Passes { post: position, .. } = initial.verdict else {
        panic!("the initial protocol state maps: {:?}", initial.verdict);
    };
    let operation = operation_identity_text(&ring_key(RING_MODEL, "Slot/put"))
        .expect("the concrete operation identity");
    let (transition, post) = systems
        .concrete
        .successors(&initial_state)
        .expect("the concrete state expands")
        .successors
        .into_iter()
        .find(|(transition, _)| transition.operation() == operation)
        .expect("put is enabled");
    let result = check_protocol_step(
        &world.refinement(),
        &systems.concrete,
        &systems.abstract_system,
        protocol,
        &position,
        &ConcreteStep {
            position: 1,
            transition: Some(&fsl_replay::ConcreteTransition::Model(transition.clone())),
            post: &post,
        },
    );
    let expected = systems
        .abstract_system
        .type_identity(&ring_key(RING_QUEUE, declared.trim_start_matches("Q::")));
    (result.verdict, expected)
}

/// FR-141-AC-15 (TC-546 step 10), FR-141-AC-16 (step 11): the node row's
/// argument lifts by the node field's declared type, never by row order.
#[trace("TC-546", "FR-141-AC-16")]
#[trace("TC-546", "FR-141-AC-15")]
#[test]
fn a_protocol_node_row_lifts_by_the_declared_field_type() {
    for cell_first in [true, false] {
        for declared in ["Q::Queue", "Q::Cell"] {
            let (verdict, expected) = node_row_verdict(declared, cell_first);
            let StepVerdict::Passes { taken, .. } = verdict else {
                panic!("{declared} (cell_first {cell_first}) lifts: {verdict:?}");
            };
            // The matched node transition carries `r` lifted to the declared
            // type's reference.
            let traces = match *taken {
                fsl_replay::Taken::ProtocolTraces(traces) => traces,
                fsl_replay::Taken::ProtocolPathRefs(paths) => {
                    paths.iter().map(|path| path.to_trace()).collect()
                }
                other => panic!("the node row takes a protocol trace: {other:?}"),
            };
            let record = traces
                .iter()
                .flat_map(|trace| &trace.transitions)
                .find_map(|transition| transition.binder_record())
                .expect("the node transition has a binder record");
            let expected = expected.expect("the declared type is an abstract type");
            let filament_exact::Value::Reference(lifted) = record else {
                panic!("{declared} (cell_first {cell_first}): r is a reference: {record:?}");
            };
            assert_eq!(
                lifted.object_type(),
                &expected,
                "{declared} (cell_first {cell_first}): r lifts to the declared type"
            );
        }
    }
}

fn counter_value(state: &fsl_semantics::model::state::ModelState) -> i64 {
    let value = state
        .populations
        .values()
        .flat_map(|objects| objects.values())
        .next()
        .and_then(|object| object.fields.get(&key(SPEC, "Counter/value")))
        .expect("the abstract counter value is present");
    match value {
        filament_exact::Value::Integer(value) => value.to_string().parse().expect("small integer"),
        other => panic!("integer counter value, got {other:?}"),
    }
}

fn run_binding(world: &World) -> fsl_replay::ProtocolBindingData {
    let protocol = world.package().checked().protocol("Run").expect("Run");
    fsl_replay::ProtocolBindingData {
        protocol: "Run".to_owned(),
        roles: vec![fsl_eval::model_subject::RoleBinding {
            role: "w".to_owned(),
            model: CAS.to_owned(),
        }],
        over: fsl_eval::model_subject::ModelInstance {
            population: key(CAS, "counters"),
            key: "c".to_owned(),
        },
        capacities: Vec::new(),
        memory: fsl_eval::simulation::protocol::ResolvedMemory::resolve(protocol, &[])
            .expect("default memory"),
    }
}

fn run_peeks(world: &World) -> SafetyOutcome {
    check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: Some(run_binding(world)),
            abstract_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the concrete protocol is admitted")
    .safety
}

fn peek_source(first: &str, fallback: &str) -> String {
    protocol_refinement().replace("run sequence Main { }", "run sequence Main {
        attempt A by w on Impl::Counter::peek contracts [] as (peekA: Impl::Counter) { true };
        attempt B by w on Impl::Counter::peek contracts [] as (peekB: Impl::Counter) { true };
    }").replace("step Impl::Counter::peek -> stutter;", &format!("history Impl::Counter.touched : Boolean = false {{ on Impl::Counter::peek : not pre(self.touched); }}
        step Impl::Run::A -> {first};
        step Impl::Counter::peek -> {fallback};"))
}

#[trace("FR-141-AC-18", "FR-214-AC-8")]
#[test]
fn protocol_history_updates_on_both_override_and_fallback() {
    for first in ["stutter", "any"] {
        let world = World::new(&peek_source(first, "stutter"));
        let outcome = run_peeks(&world);
        let SafetyOutcome::Holds { certificate, .. } = outcome else {
            panic!("two stuttering peeks must refine: {outcome:?}");
        };
        let mut at = usize::try_from(certificate.initial[0]).expect("index");
        let initial = &certificate.positions[at].history;
        for node in ["Main/A", "Main/B"] {
            let edge = certificate.successors[at].iter().find(|edge| {
                matches!(&edge.transition, Some(fsl_replay::ConcreteTransition::Protocol(step)) if step.node() == Some(node))
            }).expect("the next attempt");
            let next = usize::try_from(edge.post).expect("index");
            assert_ne!(
                certificate.positions[at].history,
                certificate.positions[next].history
            );
            at = next;
        }
        assert_eq!(&certificate.positions[at].history, initial);
    }
}

#[trace("FR-214-AC-8", "FR-136-AC-15")]
#[test]
fn protocol_attempt_fallback_by_application_with_node_override() {
    let world = World::new(&peek_source("stutter", "Spec::Counter::inc(self)"));
    let outcome = run_peeks(&world);
    let SafetyOutcome::Violated { counterexample, .. } = outcome else {
        panic!("only the second attempt must fail: {outcome:?}");
    };
    assert_eq!(counterexample.prefix.len(), 2);
    let cancel = Cancel::new();
    let request = fsl_replay::RefinementReplayRequest {
        cancel: &cancel,
        subject: SimulationCertificateRequest {
            concrete: fsl_replay::checked_subject(&world.concrete_request(UNLIMITED), Vec::new())
                .expect("checked"),
            refinement: fsl_replay::RefinementRead::name(&world.refinement()).to_owned(),
            abstract_initial: vec![world.abstract_initial()].into(),
            concrete_protocol_binding: Some(run_binding(&world)),
            abstract_protocol_binding: None,
        },
        retained: None,
        limits: ModelCheckLimits::default(),
    };
    let replay = replay_refinement_trace(&request, &counterexample).expect("replay");
    assert!(
        matches!(replay, RefinementTraceSettlement::Reproduced { .. }),
        "{replay:?}"
    );
}

#[trace("FR-214-AC-8")]
#[test]
fn protocol_non_operation_step_ignores_operation_row() {
    let source = protocol_refinement()
        .replace(
            "run sequence Main { }",
            "run sequence Main {
        fence Barrier ordering seq_cst;
        recommend Advise by w on Impl::Counter::peek contracts [] as (advice: Boolean) { true };
    }",
        )
        .replace(
            "step Impl::Counter::peek -> stutter;",
            "step Impl::Run::Barrier -> stutter;
        step Impl::Run::Advise -> stutter;
        step Impl::Counter::peek -> Spec::Counter::inc(self);",
        );
    let outcome = run_peeks(&World::new(&source));
    let SafetyOutcome::Holds { certificate, .. } = outcome else {
        panic!("a recommendation does not apply the operation: {outcome:?}");
    };
    let kinds: Vec<_> = certificate
        .successors
        .iter()
        .flatten()
        .filter_map(|edge| {
            let Some(fsl_replay::ConcreteTransition::Protocol(step)) = &edge.transition else {
                return None;
            };
            assert!(matches!(edge.taken, Taken::Stutter));
            Some(step.kind())
        })
        .collect();
    assert!(kinds.contains(&StepKind::Fence));
    assert!(kinds.contains(&StepKind::Recommend));
}

/// A selected concrete declaration requires the corresponding binding.
#[trace("TC-547")]
#[test]
fn the_engine_refuses_a_missing_concrete_protocol_binding() {
    let world = World::new(&protocol_refinement());
    assert!(world.refinement().concrete_protocol().is_some());
    let refused = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: None,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    );
    assert!(
        matches!(refused, Err(ModelCheckRefusal::ConcreteProtocolMismatch)),
        "{refused:?}"
    );
}

/// The checker independently rejects the missing concrete binding.
#[trace("TC-556")]
#[test]
fn the_certificate_checker_refuses_a_missing_concrete_protocol_binding() {
    let model = World::new(&cas_refines_counter());
    let SafetyOutcome::Holds { certificate, .. } = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &model.refinement(),
            concrete: ModelSubject {
                simulation: model.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: model.package(),
            abstract_initial: vec![model.abstract_initial()].into(),
            abstract_protocol_binding: None,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the model refinement is checked")
    .safety
    else {
        panic!("the model refinement holds");
    };
    let mut certificate = *certificate;
    certificate.refinement = "CasRun".to_owned();

    let world = World::new(&protocol_refinement());
    let refused = check_simulation_certificate(
        &SimulationCertificateRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            concrete: fsl_analyze::analyze::checked_subject(
                &world.concrete_request(UNLIMITED),
                Vec::new(),
            )
            .expect("the concrete input names its package"),
            refinement: fsl_replay::RefinementRead::name(&world.refinement()).to_owned(),
            abstract_initial: vec![world.abstract_initial()].into(),
        },
        &certificate,
        &ModelCheckLimits::default(),
        &Cancel::new(),
    );
    assert!(
        matches!(
            refused,
            Err(SimulationRefusal::Subject(ClosureRefusal::Protocol(
                fsl_eval::simulation::protocol::ProtocolRefusal::UnknownProtocol { .. }
            )))
        ),
        "{refused:?}"
    );
}

/// FSpec FR-785 "Admission" over a refinement whose abstract side is a
/// protocol: the request's `ProtocolBindingData` carries the capacity
/// binding. A bound capacity opens the protocol system; an unbound one is
/// requires-bound naming the capacity and its channel, and a binding the
/// clause does not name refuses `invalid_runtime_input`/`unknown-member`,
/// each before any state is explored.
#[trace("FSpec-TC-1911")]
#[test]
fn an_abstract_protocol_side_takes_its_capacity_binding_from_the_request() {
    use fsl_eval::model_subject::CapacityBinding;
    use fsl_eval::simulation::protocol::{CapacityRefusal, ProtocolRefusal, UnboundCapacity};
    use fsl_replay::ProtocolSystemsRefusal;

    let source = cas_twice(false, false).replace(
        "role w on Spec::Counter; scheduling adversarial;",
        "role w on Spec::Counter;\n\
         channel q from w to w carries Boolean ordering unordered delivery \
         exactly-once-premise capacity symbolic(K) overflow reject;\n\
         scheduling adversarial;",
    );
    let world = World::with_internals(
        Variant {
            peek: false,
            intended_terminal: true,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Done"]}]),
    );
    let binding = |capacities: &[(&str, u64)]| {
        capacities
            .iter()
            .map(|(name, value)| CapacityBinding {
                name: (*name).to_owned(),
                value: *value,
            })
            .collect::<Vec<_>>()
    };
    let open = |capacities: &[CapacityBinding]| {
        open_protocol_systems(
            &world.refinement(),
            &world.concrete_request(UNLIMITED),
            world.package(),
            vec![world.abstract_initial()],
            protocol_binding(&world).over,
            capacities,
        )
    };
    assert!(open(&binding(&[("K", 1)]))
        .expect("a bound capacity opens")
        .abstract_protocol
        .is_some());
    assert!(matches!(
        open(&[]),
        Err(ProtocolSystemsRefusal::UnboundCapacity(names)) if names == [UnboundCapacity {
            name: "K".to_owned(),
            channels: vec!["Twice::q".to_owned()],
        }]
    ));
    assert!(matches!(
        open(&binding(&[("Other", 1)])),
        Err(ProtocolSystemsRefusal::Capacity(CapacityRefusal::UnknownName { name })) if name == "Other"
    ));

    let check = |capacities: Vec<CapacityBinding>| {
        let mut abstract_binding = protocol_binding(&world);
        abstract_binding.capacities = capacities;
        check_refinement(
            RefinementCheckRequest {
                concrete_protocol_binding: None,
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                refinement: &world.refinement(),
                concrete: ModelSubject {
                    simulation: world.concrete_request(UNLIMITED),
                    proof_bounds: Vec::new(),
                },
                abstract_package: world.package(),
                abstract_initial: vec![world.abstract_initial()].into(),
                abstract_protocol_binding: Some(abstract_binding),
                max_depth: None,
                limits: ModelCheckLimits::default(),
                retained: None,
            },
            &Cancel::new(),
        )
    };
    assert!(matches!(
        check(Vec::new()),
        Err(ModelCheckRefusal::UnboundCapacity(_))
    ));
    assert!(matches!(
        check(binding(&[("Other", 1)])),
        Err(ModelCheckRefusal::Protocol(ProtocolRefusal::Capacity(
            CapacityRefusal::UnknownName { .. }
        )))
    ));
    assert!(check(binding(&[("K", 1)])).is_ok());
}

/// "Request item", FR-147: with no abstract subject a protocol
/// abstract side starts from the model states the mapping gives the concrete
/// initial states (its open fields ranging over the abstract constraint),
/// beside the protocol's own initial control, so the refusal case of
/// FR-148-AC-11 reaches the same verdict as with the abstract snapshot named.
#[trace("TC-1590")]
#[test]
fn an_absent_abstract_subject_starts_a_protocol_abstract_side_at_the_mapped_states() {
    let source = cas_twice(false, false).replace(
        "run sequence Main {\n\
         attempt a1 by w on Spec::Counter::inc contracts [] as (r1: Spec::Counter) { true };\n\
         attempt a2 by w on Spec::Counter::inc contracts [] as (r2: Spec::Counter) { true };\n\
         }\n\
         finish Done as (d: Boolean) { true };",
        "run sequence Main {\n\
         event Seed by w as (f: Boolean) { true };\n\
         choice Pick by w visible (f) { case offers when { f } sequence Offers { event ack by w as (worked: Boolean) { true }; } case refuses when { not f } sequence Refuses { } }\n\
         }\n\
         finish Done as (d: Boolean) { false };",
    );
    let world = World::with_internals(
        Variant {
            concrete_value: 0,
            disable_begin: true,
            peek: false,
            ..Variant::CAS
        },
        &source,
        serde_json::json!([{"refinement":"CasTwice","internal":["Spec::Twice::Seed", "Spec::Twice::Done"]}]),
    );
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: fsl_replay::AbstractInitial::Mapped,
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");
    assert!(
        matches!(outcome.safety, SafetyOutcome::HoldsUncertified { .. }),
        "the mapped initial states give the explicit-snapshot verdict: {:?}",
        outcome.safety
    );
}

/// Abstract `Spec::M` operations `flip` and `other`, neither changing the
/// visible `v` or the hidden `h`; the concrete `tick` and `tock` are always
/// enabled and change nothing.
const STARVING_CONTRACTS: &str = "pre SpecFlip using v on Spec::M::flip { true }\n\
     pre SpecOther using v on Spec::M::other { true }\n\
     post FlipStep using v on Spec::M::flip { self.v = pre(self.v) and self.h = pre(self.h) }\n\
     post OtherStep using v on Spec::M::other { self.v = pre(self.v) and self.h = pre(self.h) }\n";

/// Abstract `flip` is enabled at `v = 0` and `other` at `v = 1`, as the
/// concrete `tick` and `tock` are, so every concrete run takes both forever.
const ALTERNATING_CONTRACTS: &str = "pre SpecFlip using v on Spec::M::flip { self.v = 0 }\n\
     post FlipStep using v on Spec::M::flip { self.v = 1 and self.h = pre(self.h) }\n\
     pre SpecOther using v on Spec::M::other { self.v = 1 }\n\
     post OtherStep using v on Spec::M::other { self.v = 0 and self.h = pre(self.h) }\n\
     pre ImplTick using v on Impl::M::tick { self.v = 0 }\n\
     post ImplTicked using v on Impl::M::tick { self.v = 1 }\n\
     pre ImplTock using v on Impl::M::tock { self.v = 1 }\n\
     post ImplTocked using v on Impl::M::tock { self.v = 0 }\n";

/// A protocol of two unbounded `repeat` branches, one attempting `flip` and
/// one attempting `other`, refined by a concrete `tick` mapped to `flip` and
/// a concrete `tock` mapped to `other`.
fn forever_refinement(ensure: &str) -> String {
    format!(
        "protocol Forever using p over (m: Spec::M) on origin {{\n\
         role w on Spec::M; scheduling adversarial;\n\
         run parallel Both {{ \
         branch a sequence A {{ repeat LA by w visible () while {{ true }} \
         attempt Flip by w on Spec::M::flip contracts [SpecFlip] as (f: Spec::M) {{ true }}; }} \
         branch b sequence B {{ repeat LB by w visible () while {{ true }} \
         attempt Other by w on Spec::M::other contracts [SpecOther] as (o: Spec::M) {{ true }}; }} }} \
         join all [a, b];\n\
         finish Done as (d: Boolean) {{ true }};\n\
         }}\n\
         refinement TickForever using inf abstract Spec::Forever concrete Impl {{\n\
         population Spec::ms from Impl::ms;\n\
         object Spec::M from Impl::M {{ v = self.v; }}\n\
         step Impl::M::tick -> Spec::M::flip(self);\n\
         step Impl::M::tock -> Spec::M::other(self);\n\
         {ensure}}}"
    )
}

/// The protocol check of `world`, whose abstract protocol runs over the one
/// object `m`.
fn check_forever(
    unit: &crate::refinement_aux::Unit,
    world: &crate::refinement_aux::World<'_>,
) -> fsl_replay::RefinementOutcome {
    check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(crate::refinement_aux::UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(forever_binding(unit, world)),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted")
}

fn forever_binding(
    unit: &crate::refinement_aux::Unit,
    world: &crate::refinement_aux::World<'_>,
) -> fsl_analyze::model_check::ProtocolBindingData {
    selected_binding(
        world.package(),
        &world.refinement(),
        fsl_eval::model_subject::ModelInstance {
            population: unit.abstract_key("ms"),
            key: "m".to_owned(),
        },
    )
}

fn forever_internals() -> serde_json::Value {
    serde_json::json!([{"refinement":"TickForever","internal":[
        "fork Spec::Forever::Both","join Spec::Forever::Both","Spec::Forever::Done"]}])
}

/// FR-899-AC-10 (TC-2536): over an unbounded protocol whose `other` attempt
/// stays enabled while a concrete run takes only `tick` (and `tock` is always
/// enabled but never taken), the weak `other` requirement is refuted with
/// `HiddenUnfair{other}`, and replay rebuilds the protocol candidate graph
/// from the counterexample and reproduces it.
#[trace("TC-2536")]
#[test]
fn a_protocol_enabled_class_the_concrete_loop_never_takes_is_hidden_unfair_and_replays() {
    use crate::refinement_aux::{Unit, UNLIMITED as AUX_UNLIMITED};

    let unit = Unit::hidden_fairness_model_over(
        1,
        0,
        &["flip", "other"],
        (&["tick", "tock"], &[]),
        STARVING_CONTRACTS,
    );
    let unfair = unit.world_with_internals(
        &forever_refinement("ensure fair weak Spec::M::other;\n"),
        forever_internals(),
    );
    let outcome = check_forever(&unit, &unfair);
    assert!(
        matches!(outcome.safety, SafetyOutcome::HoldsUncertified { .. }),
        "safety outcome: {:?}",
        outcome.safety
    );
    let Some(fsl_replay::LivenessHalf::Checked(fsl_replay::ModelCheckOutcome::Violated {
        counterexample,
        ..
    })) = outcome.liveness
    else {
        panic!(
            "a protocol hidden-unfair refutation: {:?}",
            outcome.liveness
        );
    };
    let Some(fsl_replay::RefinementFailure::HiddenUnfair { constraint }) =
        counterexample.refinement.as_ref()
    else {
        panic!("HiddenUnfair: {:?}", counterexample.refinement);
    };
    assert_eq!(constraint.operation().name(), "other");
    assert!(matches!(
        replay_refinement_trace(
            &native_replay_request(
                unfair.concrete_request(AUX_UNLIMITED),
                fsl_replay::RefinementRead::name(&unfair.refinement()),
                vec![unfair.abstract_initial()],
                forever_binding(&unit, &unfair),
                &filament_exact::Cancel::new(),
            ),
            &counterexample,
        )
        .expect("counterexample replay runs"),
        RefinementTraceSettlement::Reproduced { .. }
    ));
}

/// FR-899-AC-10 (TC-2536): the same protocol over a concrete subject whose
/// `tick` and `tock` alternate, so every concrete run takes both `flip` and
/// `other` forever, satisfies both weak requirements.
#[trace("TC-2536")]
#[test]
fn a_protocol_whose_classes_every_concrete_run_takes_satisfies_their_fairness() {
    use crate::refinement_aux::Unit;

    let unit = Unit::hidden_fairness_model_over(
        1,
        0,
        &["flip", "other"],
        (&["tick", "tock"], &["v"]),
        ALTERNATING_CONTRACTS,
    );
    let fair = unit.world_with_internals(
        &forever_refinement("ensure fair weak Spec::M::flip;\nensure fair weak Spec::M::other;\n"),
        forever_internals(),
    );
    let outcome = check_forever(&unit, &fair);
    assert!(
        matches!(outcome.safety, SafetyOutcome::HoldsUncertified { .. }),
        "safety outcome: {:?}",
        outcome.safety
    );
    assert!(
        matches!(
            outcome.liveness,
            Some(fsl_replay::LivenessHalf::Checked(
                fsl_replay::ModelCheckOutcome::HoldsReduced { .. }
            ))
        ),
        "every concrete run takes both classes: {:?}",
        outcome.liveness
    );
}

/// A protocol over the abstract counter whose template `Undo` follows the
/// increment `a1`: once `Paid` and `Fail` are taken, the compensation thread
/// can `cattempt` a second increment, `cfail`, `ctimeout` or `cexpire`. The
/// refinement maps both concrete commits to `inc` and leaves `value` unmapped,
/// so the mapped state cannot tell those steps apart.
fn compensated_increment() -> &'static str {
    "profile p = \"filament.protocol.finite-global/v1\";\n\
     profile t0 = \"filament.temporal.timed/v1\";\n\
     record Fwd { ok: Boolean; }\n\
     record Try { ok: Boolean; }\n\
     protocol Comp using p over (c: Spec::Counter) on origin {\n\
     role w on Spec::Counter;\n\
     compensate Undo for Main::Paid as (fwd: Fwd) by w on Spec::Counter::inc \
     using t0 clock \"c\" {\n\
     activate first (trigger: Boolean) when { true } { }\n\
     within [0,10]; attempts 1 of Try;\n\
     retry (earlier: Try, later: Try) { false };\n\
     commit never; recover (recovery: Boolean) { true }; }\n\
     scheduling adversarial;\n\
     run sequence Main {\n\
     attempt a1 by w on Spec::Counter::inc contracts [] as (r1: Boolean) { true };\n\
     effect Paid of Main::a1 as (pd: Fwd) { true };\n\
     event Fail by w as (failed: Boolean) { true };\n\
     }\n\
     finish Done as (d: Boolean) { true };\n\
     }\n\
     refinement CompRefines using inf abstract Spec::Comp concrete Impl {\n\
     population Spec::counters from Impl::counters;\n\
     object Spec::Counter from Impl::Counter { }\n\
     step Impl::Counter::commitA -> Spec::Counter::inc(self);\n\
     step Impl::Counter::commitB -> Spec::Counter::inc(self);\n\
     step Impl::Counter::beginA -> stutter;\n\
     step Impl::Counter::beginB -> stutter;\n\
     step Impl::Counter::retryA -> stutter;\n\
     step Impl::Counter::retryB -> stutter;\n\
     }"
}

/// The decision of the concrete operations `names`, in order, from the first
/// initial state: what the last one took on the abstract side.
fn last_taken(world: &World, systems: &fsl_replay::RefinementSystems<'_>, names: &[&str]) -> Taken {
    let protocol = systems.abstract_protocol.as_ref().expect("a protocol side");
    let mut state = systems
        .concrete
        .initial_states()
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let initial = check_protocol_initial(
        &world.refinement(),
        &systems.concrete,
        &systems.abstract_system,
        protocol,
        0,
        state.state(),
    )
    .expect("initial states settle");
    let StepVerdict::Passes {
        post: mut position,
        taken: mut last,
    } = initial.verdict
    else {
        panic!("the root maps: {:?}", initial.verdict);
    };
    for (step_index, name) in (1..).zip(names) {
        let operation = operation_identity_text(&key(
            crate::refinement_fixture::CAS,
            &format!("Counter/{name}"),
        ))
        .expect("the concrete operation identity");
        let (transition, post_state) = systems
            .concrete
            .successors(&state)
            .expect("the concrete state expands")
            .successors
            .into_iter()
            .find(|(step, _)| step.operation() == operation)
            .unwrap_or_else(|| panic!("{name} is enabled"));
        let result = check_protocol_step(
            &world.refinement(),
            &systems.concrete,
            &systems.abstract_system,
            protocol,
            &position,
            &ConcreteStep {
                position: step_index,
                transition: Some(&fsl_replay::ConcreteTransition::Model(transition.clone())),
                post: &post_state,
            },
        );
        let StepVerdict::Passes { post, taken } = result.verdict else {
            panic!("{name} passes: {:?}", result.verdict);
        };
        last = taken;
        position = post;
        state = post_state;
    }
    *last
}

/// The abstract protocol systems of `world`, over its counter `c`.
fn counter_protocol_systems(world: &World) -> fsl_replay::RefinementSystems<'_> {
    open_protocol_systems(
        &world.refinement(),
        &world.concrete_request(UNLIMITED),
        world.package(),
        vec![world.abstract_initial()],
        protocol_binding(world).over,
        &[],
    )
    .expect("the compensating protocol opens")
}

/// The decision of the concrete steps `names`, in order, over
/// [`compensated_increment`] with `Paid`, `Fail` and `listed` as the internal
/// list: along each abstract trace the last one took, each step's kind and the
/// class its observation label names.
fn compensated_run(listed: &[&str], names: &[&str]) -> Vec<Vec<(StepKind, String)>> {
    let internal: Vec<&str> = ["Spec::Comp::Paid", "Spec::Comp::Fail"]
        .into_iter()
        .chain(listed.iter().copied())
        .collect();
    let world = World::with_internals(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        compensated_increment(),
        serde_json::json!([{"refinement": "CompRefines", "internal": internal}]),
    );
    let systems = counter_protocol_systems(&world);
    let protocol = systems.abstract_protocol.as_ref().expect("a protocol side");
    match last_taken(&world, &systems, names) {
        Taken::ProtocolTraces(paths) => paths
            .iter()
            .map(|path| {
                path.transitions
                    .iter()
                    .map(|step| {
                        let label =
                            fsl_replay::refinement::protocol_observation_label(protocol, step)
                                .expect("the step has an observation label");
                        (step.kind(), label.step)
                    })
                    .collect()
            })
            .collect(),
        Taken::ProtocolPathRefs(paths) => paths
            .iter()
            .map(|path| {
                path.to_trace()
                    .transitions
                    .iter()
                    .map(|step| {
                        let label =
                            fsl_replay::refinement::protocol_observation_label(protocol, step)
                                .expect("the step has an observation label");
                        (step.kind(), label.step)
                    })
                    .collect()
            })
            .collect(),
        Taken::Stutter => Vec::new(),
        other => panic!("the last step takes protocol traces or stutters: {other:?}"),
    }
}

/// The kinds of the compensation steps.
const COMPENSATION_KINDS: [StepKind; 5] = [
    StepKind::CAttempt,
    StepKind::CEnd,
    StepKind::CFail,
    StepKind::CTimeout,
    StepKind::CExpire,
];

/// After the first commit, the internal closure takes exactly the
/// compensation kinds `listed` names, given the internal entries `entries`.
fn assert_closure_takes_only(entries: &[&str], listed: &[StepKind]) {
    let traces = compensated_run(entries, &["beginA", "commitA"]);
    for kind in COMPENSATION_KINDS {
        assert_eq!(
            traces.iter().flatten().any(|(taken, _)| *taken == kind),
            listed.contains(&kind),
            "{entries:?}: {kind:?} in {traces:?}"
        );
    }
}

/// An internal template path makes the template's `cattempt` steps internal.
#[trace("TC-553", "FR-148-AC-1", "FSpec-TC-386", "FSpec-FR-432-AC-8")]
#[test]
fn an_internal_template_entry_closes_over_compensation_attempts_only() {
    assert_closure_takes_only(&["Spec::Comp::Undo"], &[StepKind::CAttempt]);
}

/// An internal `cend` entry makes the thread's end internal; a `cfail` entry
/// beside it brings the thread to where it can end.
#[trace("TC-553", "FR-148-AC-1", "FSpec-TC-386", "FSpec-FR-432-AC-8")]
#[test]
fn an_internal_cend_entry_closes_over_the_end_of_a_failed_thread() {
    assert_closure_takes_only(
        &["cfail Spec::Comp::Undo", "cend Spec::Comp::Undo"],
        &[StepKind::CFail, StepKind::CEnd],
    );
}

/// An internal `cfail` entry makes the template's failed attempts internal.
#[trace("TC-553", "FR-148-AC-1", "FSpec-TC-386", "FSpec-FR-432-AC-8")]
#[test]
fn an_internal_cfail_entry_closes_over_failed_attempts_only() {
    assert_closure_takes_only(&["cfail Spec::Comp::Undo"], &[StepKind::CFail]);
}

/// An internal `ctimeout` entry makes the template's timed-out attempts
/// internal.
#[trace("TC-553", "FR-148-AC-1", "FSpec-TC-386", "FSpec-FR-432-AC-8")]
#[test]
fn an_internal_ctimeout_entry_closes_over_timed_out_attempts_only() {
    assert_closure_takes_only(&["ctimeout Spec::Comp::Undo"], &[StepKind::CTimeout]);
}

/// An internal `cexpire` entry makes the template's expiry internal.
#[trace("TC-553", "FR-148-AC-1", "FSpec-TC-386", "FSpec-FR-432-AC-8")]
#[test]
fn an_internal_cexpire_entry_closes_over_expiry_only() {
    assert_closure_takes_only(&["cexpire Spec::Comp::Undo"], &[StepKind::CExpire]);
}

/// A compensation step's observation label names its class, the protocol
/// spelled once.
#[trace("TC-553", "FSpec-FR-379")]
#[test]
fn each_compensation_step_is_labelled_with_its_class() {
    let traces = compensated_run(
        &[
            "Spec::Comp::Undo",
            "cend Spec::Comp::Undo",
            "cfail Spec::Comp::Undo",
            "ctimeout Spec::Comp::Undo",
            "cexpire Spec::Comp::Undo",
        ],
        &["beginA", "commitA"],
    );
    let labels: std::collections::BTreeSet<(String, &str)> = traces
        .iter()
        .flatten()
        .filter(|(kind, _)| COMPENSATION_KINDS.contains(kind))
        .map(|(kind, label)| (format!("{kind:?}"), label.as_str()))
        .collect();
    assert_eq!(
        labels,
        [
            ("CAttempt", "Comp::Undo"),
            ("CEnd", "cend Comp::Undo"),
            ("CExpire", "cexpire Comp::Undo"),
            ("CFail", "cfail Comp::Undo"),
            ("CTimeout", "ctimeout Comp::Undo"),
        ]
        .into_iter()
        .map(|(kind, label)| (kind.to_owned(), label))
        .collect()
    );
}

/// The concrete `commitB` takes the compensation's `cattempt` of `inc` and
/// never `other`, which names the same application and applies nothing.
fn assert_operation_row_never_takes(other: StepKind) {
    let traces = compensated_run(&[], &["beginA", "commitA", "beginB", "commitB"]);
    let visible: Vec<StepKind> = traces
        .iter()
        .filter_map(|trace| trace.first().map(|(kind, _)| *kind))
        .collect();
    assert!(visible.contains(&StepKind::CAttempt), "{visible:?}");
    assert!(!visible.contains(&other), "{other:?} in {visible:?}");
}

/// FSpec FR-736: a failed compensation attempt is no step of its operation.
#[trace("TC-553", "FR-148-AC-1")]
#[test]
fn an_operation_row_is_not_satisfied_by_a_cfail() {
    assert_operation_row_never_takes(StepKind::CFail);
}

/// FSpec FR-736: a timed-out compensation attempt is no step of its
/// operation.
#[trace("TC-553", "FR-148-AC-1")]
#[test]
fn an_operation_row_is_not_satisfied_by_a_ctimeout() {
    assert_operation_row_never_takes(StepKind::CTimeout);
}

/// A step whose abstract traces apply `add` and fail the compensation of
/// `inc` takes the class of `add` and not the class of `inc`.
#[trace("TC-657", "FR-212-AC-5")]
#[test]
fn a_failed_compensation_attempt_takes_no_abstract_operation_class() {
    let world = failing_compensation();
    let systems = counter_protocol_systems(&world);
    let taken = last_taken(&world, &systems, &["bump"]);
    let kinds: Vec<StepKind> = match &taken {
        Taken::ProtocolTraces(paths) => paths
            .iter()
            .flat_map(|path| path.transitions.iter().map(|step| step.kind()))
            .collect(),
        Taken::ProtocolPathRefs(paths) => paths
            .iter()
            .flat_map(|path| {
                path.to_trace()
                    .transitions
                    .iter()
                    .map(|step| step.kind())
                    .collect::<Vec<_>>()
            })
            .collect(),
        other => panic!("protocol traces: {other:?}"),
    };
    assert!(kinds.contains(&StepKind::CFail), "{kinds:?}");
    assert!(!kinds.contains(&StepKind::CAttempt), "{kinds:?}");

    let fairness: Vec<_> = world
        .refinement()
        .facts()
        .abstract_operation_fairness()
        .cloned()
        .collect();
    let classes =
        fsl_replay::refinement::abstract_classes(&systems.abstract_system, &fairness, &[])
            .expect("both constraints name declared operations");
    let takes: Vec<bool> = classes
        .iter()
        .map(|class| fsl_replay::refinement::abstract_class_is_taken_by(class, &taken))
        .collect();
    assert_eq!(takes, [true, false], "add, then inc");
}

/// FR-148-AC-15 (TC-553): the repeated compensation shape reaches the
/// hand-set depth-2 horizon.
#[trace("TC-553", "FR-148-AC-15")]
#[test]
fn a_loop_of_failed_compensation_attempts_reaches_the_hand_set_depth_two_horizon() {
    let world = failing_compensation();
    let limits = ModelCheckLimits::default();
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: Some(2),
            limits,
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");

    assert!(
        matches!(
            outcome.safety,
            SafetyOutcome::BoundReached { depth: 2, stats }
                if stats.depth == 2 && stats.product_edges >= 2
        ),
        "the repeated compensation shape reaches the hand-set depth-2 horizon: {:?}",
        outcome.safety
    );
}

/// FR-148-AC-8 (TC-553): repeated failed compensation attempts do not make
/// the abstract `inc` operation fair when the concrete loop never takes it.
#[trace("TC-553", "FR-148-AC-8")]
#[test]
fn a_loop_of_failed_compensation_attempts_leaves_the_operation_unfair() {
    let world = failing_compensation();
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_transitions = 1;
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: None,
            limits,
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");

    assert!(
        matches!(
            outcome.safety,
            SafetyOutcome::Stopped {
                cause: fsl_replay::IncompleteCause::ResourceExhausted,
                limit: Some(fsl_replay::ReachedLimit {
                    limit: fsl_replay::ModelCheckLimit::MaxTransitions,
                    value: 1
                }),
                ..
            }
        ),
        "the tight closure budget stops as incomplete: {:?}",
        outcome.safety
    );
}

/// FR-148-AC-15 (TC-553): initial protocol closure work shares one product
/// transition budget across distinct concrete initial states.
#[trace("TC-553", "FR-148-AC-15")]
#[test]
fn protocol_initial_closures_share_the_product_transition_budget() {
    let mut world = World::with(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &cas_twice(false, false),
    );
    let first = world.concrete_initial();
    let second = world.concrete_initial_busy_a();
    let mut concrete = world.concrete_request(UNLIMITED);
    concrete.initial = vec![first, second];
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_transitions = 1;
    let outcome = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: concrete,
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: Some(0),
            limits,
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the abstract protocol subject is admitted");

    assert!(
        matches!(
            outcome.safety,
            SafetyOutcome::Stopped {
                cause: fsl_replay::IncompleteCause::ResourceExhausted,
                limit: Some(fsl_replay::ReachedLimit {
                    limit: fsl_replay::ModelCheckLimit::MaxTransitions,
                    value
                }),
                ..
            } if value == 1
        ),
        "the second initial closure exceeds the shared budget: {:?}",
        outcome.safety
    );
}

/// A truncated refinement product is incomplete even when an explored copy
/// has already produced useful witness state.
#[trace("FR-621-AC-37", "FR-148-AC-15")]
#[test]
fn refinement_budget_exhaustion_has_no_partial_proof() {
    use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};

    let world = World::with(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &cas_twice(false, false),
    );
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_transitions = 1;
    let mut accounting = ItemAccounting::new(
        fsl_foundation::RequestIndex::new(0),
        AccountingSettlement::Result,
    );
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1,
            output_bytes: u64::MAX,
        },
    );
    let outcome = fsl_engine_explicit::model_check::check_refinement_with_accounting(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: Some(0),
            limits,
            retained: None,
        },
        &Cancel::new(),
        &mut output_owner,
        &mut accounting,
    )
    .expect("the abstract protocol subject is admitted");

    assert!(
        matches!(
            outcome.safety,
            SafetyOutcome::Stopped {
                cause: fsl_replay::IncompleteCause::ResourceExhausted,
                limit: Some(fsl_replay::ReachedLimit {
                    limit: fsl_replay::ModelCheckLimit::MaxTransitions,
                    value: 1
                }),
                ..
            }
        ),
        "successor exhaustion must not produce a partial proof: {:?}",
        outcome.safety
    );
}

/// Shared work denial happens before the nested abstract protocol step.
#[trace("FR-148-AC-15")]
#[test]
fn refinement_shared_work_exhaustion_precedes_nested_step() {
    let world = World::with(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &cas_twice(false, false),
    );
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::MAX,
        },
    );
    let mut accounting = ItemAccounting::new(
        fsl_foundation::RequestIndex::new(0),
        AccountingSettlement::Result,
    );
    let outcome = fsl_engine_explicit::model_check::check_refinement_with_accounting(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: Some(protocol_binding(&world)),
            max_depth: Some(0),
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
        &mut output_owner,
        &mut accounting,
    )
    .expect("the abstract protocol subject is admitted");

    assert!(matches!(
        outcome.safety,
        SafetyOutcome::Stopped {
            cause: fsl_replay::IncompleteCause::ResourceExhausted,
            limit: Some(fsl_replay::ReachedLimit {
                limit: fsl_replay::ModelCheckLimit::EvaluationMeter {
                    counter: filament_exact::LimitKind::WorkUnits
                },
                value: 0
            }),
            stats: fsl_replay::RunStats {
                product_edges: 0,
                ..
            }
        }
    ));
}

/// Initial abstract mapping spends the same request W owner before reading
/// mapping rows, so a zero grant cannot construct a candidate position.
#[trace("FR-148-AC-15")]
#[test]
fn refinement_initial_map_uses_shared_work() {
    let world = World::with(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &cas_twice(false, false),
    );
    let run = |work_units| {
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units,
                output_bytes: u64::MAX,
            },
        );
        let mut accounting = ItemAccounting::new(
            fsl_foundation::RequestIndex::new(0),
            AccountingSettlement::Result,
        );
        let outcome = fsl_engine_explicit::model_check::check_refinement_with_accounting(
            RefinementCheckRequest {
                concrete_protocol_binding: None,
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                refinement: &world.refinement(),
                concrete: ModelSubject {
                    simulation: world.concrete_request(UNLIMITED),
                    proof_bounds: Vec::new(),
                },
                abstract_package: world.package(),
                abstract_initial: vec![world.abstract_initial()].into(),
                abstract_protocol_binding: None,
                max_depth: Some(0),
                limits: ModelCheckLimits::default(),
                retained: None,
            },
            &Cancel::new(),
            &mut output_owner,
            &mut accounting,
        )
        .expect("the abstract subject is admitted");
        (output_owner, outcome)
    };
    let (unlimited_owner, unlimited) = run(u64::MAX);
    let exact_work = unlimited_owner.work_units();
    assert_eq!(
        exact_work, 2,
        "one object mapping row and one abstract root"
    );
    assert!(!matches!(unlimited.safety, SafetyOutcome::Stopped { .. }));
    let (exact_owner, exact) = run(exact_work);
    assert_eq!(exact_owner.work_units(), exact_work);
    assert!(!matches!(exact.safety, SafetyOutcome::Stopped { .. }));
    let (short_owner, short) = run(exact_work - 1);
    assert_eq!(short_owner.work_units(), exact_work - 1);
    assert!(matches!(
        short.safety,
        SafetyOutcome::Stopped {
            cause: fsl_replay::IncompleteCause::ResourceExhausted,
            limit: Some(fsl_replay::ReachedLimit {
                limit: fsl_replay::ModelCheckLimit::EvaluationMeter {
                    counter: filament_exact::LimitKind::WorkUnits,
                },
                value,
            }),
            ..
        } if value == exact_work - 1
    ));
}

/// The no-protocol initial mapping charges its canonical mapped/candidate
/// keys to the same retained-byte ledger before publishing a position.
#[trace("FR-255-AC-29", "FR-148-AC-15")]
#[test]
fn refinement_initial_map_retention_exact_fit_and_one_short() {
    use fsl_foundation::{budget::OutputAdmission, Setting};
    use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};

    let world = World::with(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &cas_twice(false, false),
    );
    let run = |bound: Option<u64>| {
        let cancel = Cancel::new();
        let mut bounds = fsl_analyze::analyze::EngineBounds::default();
        if let Some(bound) = bound {
            assert!(bounds.set(Setting::AnalysisRetainedBytes, bound));
        }
        let retained = bounds.item_budget(UNLIMITED, &cancel);
        let mut output_owner =
            OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
                work_units: u64::MAX,
                output_bytes: u64::MAX,
            });
        let mut accounting = ItemAccounting::new(
            fsl_foundation::RequestIndex::new(0),
            AccountingSettlement::Result,
        );
        let outcome = fsl_engine_explicit::model_check::check_refinement_with_accounting(
            RefinementCheckRequest {
                concrete_protocol_binding: None,
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                refinement: &world.refinement(),
                concrete: ModelSubject {
                    simulation: world.concrete_request(UNLIMITED),
                    proof_bounds: Vec::new(),
                },
                abstract_package: world.package(),
                abstract_initial: vec![world.abstract_initial()].into(),
                abstract_protocol_binding: None,
                max_depth: Some(0),
                limits: ModelCheckLimits::default(),
                retained: Some(&retained),
            },
            &cancel,
            &mut output_owner,
            &mut accounting,
        )
        .expect("the abstract subject is admitted");
        (
            outcome,
            retained
                .consumed(Setting::AnalysisRetainedBytes)
                .expect("R ledger is held"),
        )
    };
    let (unlimited, exact) = run(None);
    assert!(exact > 0, "initial mapping retains canonical evidence");
    assert!(!matches!(unlimited.safety, SafetyOutcome::Stopped { .. }));
    let (fits, paid) = run(Some(exact));
    assert_eq!(paid, exact);
    assert!(!matches!(fits.safety, SafetyOutcome::Stopped { .. }));
    let (short, _) = run(Some(exact - 1));
    assert!(matches!(
        short.safety,
        SafetyOutcome::Stopped {
            cause: fsl_replay::IncompleteCause::ResourceExhausted,
            limit: Some(fsl_replay::ReachedLimit {
                limit: fsl_replay::ModelCheckLimit::AnalysisRetainedBytes,
                value,
            }),
            ..
        } if value == exact - 1
    ));
}

/// Protocol closure candidate generation spends the request owner inside the
/// closure, beyond the outer product edge admission.
#[trace("FR-148-AC-15")]
#[test]
fn refinement_shared_work_charges_protocol_closure_candidates() {
    use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};

    let world = World::with(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &cas_twice(false, false),
    );
    let run = |work_units| {
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units,
                output_bytes: u64::MAX,
            },
        );
        let mut accounting = ItemAccounting::new(
            fsl_foundation::RequestIndex::new(0),
            AccountingSettlement::Result,
        );
        let outcome = fsl_engine_explicit::model_check::check_refinement_with_accounting(
            RefinementCheckRequest {
                concrete_protocol_binding: None,
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                refinement: &world.refinement(),
                concrete: ModelSubject {
                    simulation: world.concrete_request(UNLIMITED),
                    proof_bounds: Vec::new(),
                },
                abstract_package: world.package(),
                abstract_initial: vec![world.abstract_initial()].into(),
                abstract_protocol_binding: Some(protocol_binding(&world)),
                max_depth: Some(0),
                limits: ModelCheckLimits::default(),
                retained: None,
            },
            &Cancel::new(),
            &mut output_owner,
            &mut accounting,
        )
        .expect("the abstract protocol subject is admitted");
        (output_owner, outcome)
    };
    let (initial_fit_owner, initial_fit) = run(4);
    assert_eq!(initial_fit_owner.work_units(), 4);
    assert!(!matches!(initial_fit.safety, SafetyOutcome::Stopped { .. }));
    let (initial_short_owner, initial_short) = run(3);
    assert_eq!(initial_short_owner.work_units(), 3);
    assert!(matches!(
        initial_short.safety,
        SafetyOutcome::Stopped {
            cause: fsl_replay::IncompleteCause::ResourceExhausted,
            limit: Some(fsl_replay::ReachedLimit {
                limit: fsl_replay::ModelCheckLimit::EvaluationMeter {
                    counter: filament_exact::LimitKind::WorkUnits,
                },
                value: 3,
            }),
            stats: fsl_replay::RunStats {
                product_edges: 0,
                ..
            }
        }
    ));
    let (unlimited_owner, unlimited) = run(u64::MAX);
    let exact_work = unlimited_owner.work_units();
    assert!(exact_work > 2, "the route charges closure checkpoints too");
    assert!(!matches!(unlimited.safety, SafetyOutcome::Stopped { .. }));
    let (exact_owner, exact) = run(exact_work);
    assert_eq!(exact_owner.work_units(), exact_work);
    assert!(!matches!(exact.safety, SafetyOutcome::Stopped { .. }));
    let (output_owner, outcome) = run(exact_work - 1);
    assert_eq!(output_owner.work_units(), exact_work - 1);
    assert!(matches!(
        outcome.safety,
        SafetyOutcome::Stopped {
            cause: fsl_replay::IncompleteCause::ResourceExhausted,
            limit: Some(fsl_replay::ReachedLimit {
                limit: fsl_replay::ModelCheckLimit::EvaluationMeter {
                    counter: filament_exact::LimitKind::WorkUnits
                },
                value,
            }),
            stats: fsl_replay::RunStats {
                product_edges: 1,
                ..
            }
        } if value == exact_work - 1
    ));
}

#[trace("FR-148-AC-15")]
#[test]
fn refinement_shared_work_charges_no_protocol_mapping_checkpoints() {
    use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};

    let world = World::with(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &cas_twice(false, false),
    );
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1,
            output_bytes: u64::MAX,
        },
    );
    let mut accounting = ItemAccounting::new(
        fsl_foundation::RequestIndex::new(0),
        AccountingSettlement::Result,
    );
    let outcome = fsl_engine_explicit::model_check::check_refinement_with_accounting(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            abstract_protocol_binding: None,
            max_depth: Some(0),
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
        &mut output_owner,
        &mut accounting,
    )
    .expect("the abstract model subject is admitted");
    assert_eq!(output_owner.work_units(), 1);
    assert!(
        matches!(
            &outcome.safety,
            SafetyOutcome::Stopped {
                cause: fsl_replay::IncompleteCause::ResourceExhausted,
                limit: Some(fsl_replay::ReachedLimit {
                    limit: fsl_replay::ModelCheckLimit::EvaluationMeter {
                        counter: filament_exact::LimitKind::WorkUnits,
                    },
                    value: 1,
                }),
                stats: fsl_replay::RunStats {
                    product_edges: 1,
                    ..
                },
            }
        ),
        "nested mapping cannot run after the outer edge consumes the owner: {:?}",
        outcome.safety
    );
}

/// The refinement producer uses its owning R ledger through graph retention:
/// exact fit completes, while one byte less stops without a partial proof.
#[trace("FR-148-AC-15", "FR-255-AC-43")]
#[test]
fn refinement_producer_retained_budget_exact_fit_and_one_short() {
    use fsl_foundation::Setting;

    let world = World::with(
        Variant {
            peek: false,
            ..Variant::CAS
        },
        &cas_twice(false, false),
    );
    let run = |bound: Option<u64>| {
        let cancel = Cancel::new();
        let mut bounds = fsl_analyze::analyze::EngineBounds::default();
        if let Some(bound) = bound {
            assert!(bounds.set(Setting::AnalysisRetainedBytes, bound));
        }
        let retained = bounds.item_budget(UNLIMITED, &cancel);
        let outcome = check_refinement(
            RefinementCheckRequest {
                concrete_protocol_binding: None,
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                refinement: &world.refinement(),
                concrete: ModelSubject {
                    simulation: world.concrete_request(UNLIMITED),
                    proof_bounds: Vec::new(),
                },
                abstract_package: world.package(),
                abstract_initial: vec![world.abstract_initial()].into(),
                abstract_protocol_binding: Some(protocol_binding(&world)),
                max_depth: Some(0),
                limits: ModelCheckLimits::default(),
                retained: Some(&retained),
            },
            &cancel,
        )
        .expect("the refinement route returns a typed result");
        let charged = retained
            .consumed(Setting::AnalysisRetainedBytes)
            .expect("request R ledger owns this setting");
        (outcome, charged)
    };

    let (_, exact) = run(None);
    let (fits, charged) = run(Some(exact));
    assert_eq!(charged, exact);
    assert!(
        !matches!(fits.safety, SafetyOutcome::Stopped { .. }),
        "{fits:?}"
    );
    let (short, _) = run(Some(exact.saturating_sub(1)));
    assert!(
        matches!(
            short.safety,
            SafetyOutcome::Stopped {
                cause: fsl_replay::IncompleteCause::ResourceExhausted,
                limit: Some(fsl_replay::ReachedLimit {
                    limit: fsl_replay::ModelCheckLimit::AnalysisRetainedBytes,
                    value,
                }),
                ..
            } if value == exact.saturating_sub(1)
        ),
        "one byte short cannot publish a refinement proof: {short:?}"
    );
}
