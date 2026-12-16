// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-141-AC-9, FR-145-AC-6 (TC-555, TC-550): an abstract contract that costs
//! more than the per-evaluation meter stops the run with the limit and its
//! value; it is neither a fault nor a parity disagreement.

use std::sync::OnceLock;

use filament_exact::{Cancel, ScalarLimits};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
use fsl_analyze::model_check::{check_refinement, RefinementCheckRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{operation_identity_text, ModelSimState};
use fsl_replay::refinement::{check_step, map_state, open_systems};
use fsl_replay::{
    check_simulation_certificate, replay_refinement_trace, settle_refinement_safety, ConcreteStep,
    CounterexampleKind, Execution, HistoryValues, IncompleteCause, ModelCheckLimit,
    ModelCheckLimits, ModelStep, ReachedLimit, RefinementFailure, RefinementPosition,
    RefinementSystems, RefinementTraceSettlement, SafetyOutcome, SimulationCertificateRequest,
    StepRejection, StepVerdict, TemporalCertificateCheck, TemporalCounterexample, TerminalValue,
};
use ix_trace_rs::trace;

use crate::ring_world::{key, ring_state, RingWorld, Variant, QUEUE, RING, UNLIMITED};

/// `UNLIMITED` with the work-unit budget `work`.
fn meter(work: u64) -> ScalarLimits {
    ScalarLimits {
        work_units: work,
        ..UNLIMITED
    }
}

fn run(world: &RingWorld, work: u64) -> SafetyOutcome {
    check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(meter(work)),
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
    .expect("the refinement is checked")
    .safety
}

/// The least per-evaluation budget under which the light ring model, whose
/// concrete contracts, rows and arguments are `HeavyEnq`'s, holds: `B`. The
/// integration tests share this value so the search runs only once.
fn budget() -> u64 {
    static BUDGET: OnceLock<u64> = OnceLock::new();
    *BUDGET.get_or_init(|| {
        let light = RingWorld::new();
        let maximum = 1 << 20;
        let (mut low, mut high) = (1, 1);
        loop {
            if matches!(run(&light, high), SafetyOutcome::Holds { .. }) {
                break;
            }
            if high == maximum {
                return high;
            }
            low = high + 1;
            high = (high * 2).min(maximum);
        }
        while low < high {
            let middle = low + (high - low) / 2;
            if matches!(run(&light, middle), SafetyOutcome::Holds { .. }) {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        low
    })
}

/// The certificate request of `world` under the work-unit budget `work`.
fn certified(world: &RingWorld, work: u64) -> SimulationCertificateRequest<'_> {
    SimulationCertificateRequest {
        concrete_protocol_binding: None,
        abstract_protocol_binding: None,
        concrete: fsl_analyze::analyze::checked_subject(
            &world.concrete_request(meter(work)),
            Vec::new(),
        )
        .expect("the concrete input names its package"),
        refinement: fsl_replay::RefinementRead::name(&world.refinement()).to_owned(),
        abstract_initial: vec![world.abstract_initial()].into(),
    }
}

fn heavy() -> RingWorld {
    RingWorld::variant(Variant {
        heavy: 150,
        ..Variant::default()
    })
}

fn systems<'w>(world: &'w RingWorld, work: u64) -> RefinementSystems<'w> {
    open_systems(
        &world.refinement(),
        &world.concrete_request(meter(work)),
        world.package(),
        vec![world.abstract_initial()],
    )
    .expect("the subjects open")
}

/// The `put(1)` step from the empty queue: its transition, the state it
/// reaches, and the position before it.
fn put(
    world: &RingWorld,
    systems: &RefinementSystems<'_>,
) -> (ModelTransition, ModelSimState, RefinementPosition) {
    let pre = ring_state(&systems.concrete, 0, 0, [0, 0]);
    let post = ring_state(&systems.concrete, 0, 1, [1, 0]);
    let text = operation_identity_text(&key(RING, "Slot/put")).expect("a text");
    let wanted = systems.concrete.state_key_of(&post).expect("a key").0;
    let (transition, reached) = systems
        .concrete
        .expand_state(&pre)
        .expect("the state expands")
        .successors
        .into_iter()
        .find(|(transition, reached)| {
            transition.operation() == text
                && systems
                    .concrete
                    .state_key_of(reached.state())
                    .expect("a key")
                    .0
                    == wanted
        })
        .expect("put(1) takes the empty ring to one item");
    let mapped = map_state(
        &world.refinement(),
        &systems.concrete,
        &systems.abstract_system,
        &pre,
        &HistoryValues::default(),
    )
    .expect("the state maps");
    (
        transition,
        reached,
        RefinementPosition {
            concrete_protocol: None,
            concrete: pre,
            history: HistoryValues::default(),
            abstract_states: vec![mapped.visible],
            candidate_clock_blocks: vec![0],
            abstract_protocol_states: Vec::new(),
        },
    )
}

/// FR-141-AC-9 (TC-555 step 5): with the meter at `B`, `check_step` on
/// `put(1)` from the empty queue stops with `EvaluationMeter` and value `B`,
/// not a fault.
#[trace("TC-555", "FR-141-AC-9")]
#[test]
fn an_abstract_contract_over_the_budget_stops_the_step_check() {
    let b = budget();
    let world = heavy();
    let systems = systems(&world, b);
    let (transition, reached, pre) = put(&world, &systems);
    let result = check_step(
        &world.refinement(),
        &systems.concrete,
        &systems.abstract_system,
        &pre,
        &ConcreteStep {
            position: 1,
            transition: Some(&fsl_replay::ConcreteTransition::Model(transition)),
            post: &reached,
        },
    );
    let StepVerdict::Stopped(limit) = result.verdict else {
        panic!("the check stops: {:?}", result.verdict);
    };
    assert_eq!(
        limit,
        ReachedLimit {
            limit: ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::WorkUnits
            },
            value: b
        }
    );
}

/// FR-141-AC-9 (TC-555 step 5): FR-142 over `HeavyEnq` with that meter ends
/// `Stopped{ResourceExhausted, {EvaluationMeter, B}}`, and FR-144 settles it
/// as V-7: `resource-incomplete`, `Incomplete(LimitReached{..})`, never
/// `Failed`.
#[trace("TC-555", "FR-141-AC-9")]
#[test]
fn a_run_over_the_budget_stops_and_settles_incomplete() {
    let b = budget();
    let world = heavy();
    let outcome = run(&world, b);
    let SafetyOutcome::Stopped { cause, limit, .. } = &outcome else {
        panic!("the run stops: {outcome:?}");
    };
    assert!(matches!(cause, IncompleteCause::ResourceExhausted));
    let reached = ReachedLimit {
        limit: ModelCheckLimit::EvaluationMeter {
            counter: filament_exact::LimitKind::WorkUnits,
        },
        value: b,
    };
    assert_eq!(*limit, Some(reached));
    let limits = ModelCheckLimits::default();
    let analyze_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&analyze_limits);
    let record = settle_refinement_safety(
        outcome,
        &fsl_replay::RefinementReplayRequest {
            subject: certified(&world, b),
            limits,
            cancel: &Cancel::new(),
            retained: None,
        },
        &mut output_admission,
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        record.value(),
        TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::WorkUnits,
            },
            value,
            required: None,
        }) if *value == b
    ));
    assert_eq!(record.execution(), Execution::ResourceIncomplete);
    assert_eq!(record.limit_reached(), Some(reached));
}

/// FR-149-AC-5 (TC-556 step 6): a `HeavyEnq` certificate built under a meter
/// larger than `B` is accepted there, and checked under the meter `B` stops
/// with `EvaluationMeter` and `B`, never `Rejected`.
#[trace("TC-556", "FR-149-AC-5")]
#[test]
fn a_certificate_checked_over_the_budget_stops_not_rejects() {
    let b = budget();
    let world = heavy();
    let SafetyOutcome::Holds { certificate, .. } = run(&world, UNLIMITED.work_units) else {
        panic!("HeavyEnq holds under a larger meter");
    };
    let check = |work| {
        check_simulation_certificate(
            &certified(&world, work),
            &certificate,
            &ModelCheckLimits::default(),
            &Cancel::new(),
        )
        .expect("the certificate is checked")
    };
    assert!(matches!(
        check(UNLIMITED.work_units),
        TemporalCertificateCheck::Accepted
    ));
    assert!(matches!(
        check(b),
        TemporalCertificateCheck::Stopped(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::WorkUnits,
            },
            value,
            required: None,
        }) if value == b
    ));
}

/// FR-149-AC-5 and ADR-018 PC-2 (TC-556): a true certificate checked under a
/// smaller meter is never `Rejected`: when the meter runs out in a mapping
/// row, a step-row argument or a concrete contract the check stops naming
/// `EvaluationMeter`.
#[trace("TC-556", "FR-149-AC-5")]
#[test]
fn a_true_certificate_under_a_small_meter_never_rejects() {
    let world = RingWorld::new();
    let SafetyOutcome::Holds { certificate, .. } = run(&world, UNLIMITED.work_units) else {
        panic!("the light ring holds under a large meter");
    };
    let mut stopped = 0;
    for work in [1, 5, 20, 50, 100, 200, 400, 800, 1600] {
        let check = check_simulation_certificate(
            &certified(&world, work),
            &certificate,
            &ModelCheckLimits::default(),
            &Cancel::new(),
        )
        .expect("the certificate is checked");
        match check {
            TemporalCertificateCheck::Accepted => {}
            TemporalCertificateCheck::Stopped(IncompleteCause::LimitReached {
                limit,
                value,
                ..
            }) => {
                assert_eq!(
                    (limit, value),
                    (
                        ModelCheckLimit::EvaluationMeter {
                            counter: filament_exact::LimitKind::WorkUnits
                        },
                        work
                    )
                );
                stopped += 1;
            }
            other => panic!("work {work}: a true certificate is not rejected: {other:?}"),
        }
    }
    assert!(stopped > 1);
}

/// FR-145-AC-6 (TC-550 step 5): replaying a hand-built payload, a recorded
/// `AbstractStepRejected` over `HeavyEnq`'s `put(1)` step, under the meter
/// `B` settles V-7 with the limit and value, never `ReplayParity`.
#[trace("TC-550", "FR-145-AC-6")]
#[test]
fn a_replay_over_the_budget_settles_incomplete_not_parity() {
    let b = budget();
    let world = heavy();
    let systems = systems(&world, b);
    let (transition, reached, _) = put(&world, &systems);
    let state_key = systems
        .concrete
        .state_key(
            &reached,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .expect("a key")
        .1;
    let recorded = RefinementFailure::AbstractStepRejected {
        position: 1,
        transition: ModelTransition::new(
            operation_identity_text(&key(QUEUE, "Queue/enq")).expect("a text"),
            transition.receiver().map(str::to_owned),
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("an identity"),
        cause: StepRejection::Postcondition,
    };
    let payload = TemporalCounterexample {
        initial_state: 0,
        prefix: vec![ModelStep {
            transition: fsl_replay::ConcreteTransition::Model(transition),
            post_state: state_key,
            delay: None,
        }],
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: None,
        refinement: Some(recorded),
        blocked: Vec::new(),
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let replay_request = fsl_replay::RefinementReplayRequest {
        cancel: &filament_exact::Cancel::new(),
        subject: certified(&world, b),
        limits: ModelCheckLimits::default(),
        retained: None,
    };
    let settlement = replay_refinement_trace(&replay_request, &payload).expect("the trace replays");
    let RefinementTraceSettlement::Stopped(limit) = settlement else {
        panic!("the replay stops: {settlement:?}");
    };
    let reached = ReachedLimit {
        limit: ModelCheckLimit::EvaluationMeter {
            counter: filament_exact::LimitKind::WorkUnits,
        },
        value: b,
    };
    assert_eq!(limit, reached);
    let analyze_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&analyze_limits);
    let record = settle_refinement_safety(
        SafetyOutcome::Violated {
            counterexample: Box::new(payload),
            stats: Default::default(),
        },
        &replay_request,
        &mut output_admission,
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        record.value(),
        TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::WorkUnits,
            },
            value,
            required: None,
        }) if *value == b
    ));
    assert_eq!(record.execution(), Execution::ResourceIncomplete);
}

/// FR-126-AC-26 (TC-521): `check_refinement` keys its initial set one state at
/// a time and refuses at `max_states` before keying the rest. Three equal
/// initial states are all keyed under the default budget, but none
/// under `max_states` 0, which refuses with `MaxStates` naming 0.
#[trace("TC-521", "TC-3245", "FR-126-AC-26", "FR-126-AC-34")]
#[test]
fn refinement_refuses_at_max_states_before_keying_the_later_initial_states() {
    let world = RingWorld::with(
        Variant::default(),
        &crate::ring_world::ring_is_queue("items = sequence[];"),
    );
    let check = |max_states: usize, spill_memory_ceiling_bytes| {
        let mut simulation = world.concrete_request(UNLIMITED);
        let first = simulation.initial[0].clone();
        simulation.initial = vec![first.clone(), first.clone(), first];
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_states = max_states;
        let before = fsl_analyze::model_check::keyed_initial_states();
        let outcome = check_refinement(
            RefinementCheckRequest {
                concrete_protocol_binding: None,
                abstract_protocol_binding: None,
                fingerprint: None,
                spill_memory_ceiling_bytes,
                refinement: &world.refinement(),
                concrete: ModelSubject {
                    simulation,
                    proof_bounds: Vec::new(),
                },
                abstract_package: world.package(),
                abstract_initial: vec![world.abstract_initial()].into(),
                max_depth: Some(0),
                limits,
                retained: None,
            },
            &Cancel::new(),
        )
        .expect("the refinement is checked")
        .safety;
        (
            outcome,
            fsl_analyze::model_check::keyed_initial_states() - before,
        )
    };
    for ceiling in [None, Some(1024)] {
        let (outcome, keyed) = check(ModelCheckLimits::default().limits.max_states, ceiling);
        assert!(
            matches!(outcome, SafetyOutcome::BoundReached { depth: 0, .. }),
            "{outcome:?}"
        );
        assert_eq!(keyed, 3, "every initial state is keyed within the budget");
        let (outcome, keyed) = check(0, ceiling);
        assert!(
            matches!(
                outcome,
                SafetyOutcome::Stopped {
                    cause: IncompleteCause::ResourceExhausted,
                    limit: Some(ReachedLimit {
                        limit: ModelCheckLimit::MaxStates,
                        value: 0,
                    }),
                    ..
                }
            ),
            "{outcome:?}"
        );
        assert_eq!(
            keyed, 0,
            "the zero-budget crossing root is not constructed or keyed"
        );
    }
}

#[test]
#[trace("TC-3245", "FR-126-AC-34", "FR-126-AC-26")]
fn spilled_refinement_maps_duplicate_roots_to_one_certificate_position() {
    let world = heavy();
    let run = |spill_memory_ceiling_bytes| {
        let mut simulation = world.concrete_request(UNLIMITED);
        simulation.initial = vec![simulation.initial[0].clone(); 3];
        let result = check_refinement(
            RefinementCheckRequest {
                concrete_protocol_binding: None,
                abstract_protocol_binding: None,
                fingerprint: None,
                spill_memory_ceiling_bytes,
                refinement: &world.refinement(),
                concrete: ModelSubject {
                    simulation,
                    proof_bounds: Vec::new(),
                },
                abstract_package: world.package(),
                abstract_initial: fsl_replay::AbstractInitial::Mapped,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                retained: None,
            },
            &Cancel::new(),
        )
        .expect("mapped refinement");
        let SafetyOutcome::Holds { certificate, stats } = result.safety else {
            panic!("the ring refines the mapped queue: {result:?}")
        };
        assert_eq!(certificate.initial, [0, 0, 0]);
        (certificate, stats)
    };
    assert_eq!(run(Some(1024)), run(None));
}
