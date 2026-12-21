// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-142, FR-144 and FR-145 (TC-547, TC-549, TC-550, TC-554): the safety
//! half of a refinement with a history field or a hidden abstract field, its
//! counterexamples' replay and its settlement, over `RegisterHistory` and
//! `Coin`.

use crate::route::TestRoot;
use filament_exact::Undefined;
use filament_semantic_value::catalog::{UndefinedReason, UndefinedRecord};
use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
use fsl_analyze::model_check::{check_refinement, RefinementCheckRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::operation_identity_text;
use fsl_replay::refinement::open_systems;
use fsl_replay::{
    check_simulation_certificate, replay_refinement_trace, settle_refinement_safety,
    CounterexampleKind, InconclusiveCause, MappingRowRef, MappingSite, ModelCheckLimits,
    ModelCheckRecord, ObjectKey, RefinementFailure, RefinementOutcome, RefinementTraceSettlement,
    ResultLabel, SafetyOutcome, SafetyUndecided, SettlementBasis, SimulationCertificateRequest,
    StepRejection, TemporalCertificateCheck, TemporalCounterexample, TerminalValue, UndefinedLocus,
    Undetermined,
};
use ix_trace_rs::trace;

use crate::refinement_aux::{
    coin_refines, coin_refines_extended, int, register_history, Unit, World, INV, LAST, PARITY,
    WRITES,
};

mod package_history;

fn run(world: &World<'_>) -> SafetyOutcome {
    let RefinementOutcome { safety, .. } = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the refinement is checked");
    safety
}

fn violated(outcome: SafetyOutcome) -> TemporalCounterexample<fsl_replay::ConcreteTransition> {
    let SafetyOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the refinement is violated: {outcome:?}");
    };
    *counterexample
}

fn replay(
    world: &World<'_>,
    payload: &TemporalCounterexample<fsl_replay::ConcreteTransition>,
) -> Result<RefinementTraceSettlement, fsl_replay::ReplayRefusal> {
    replay_refinement_trace(
        &fsl_replay::RefinementReplayRequest {
            subject: SimulationCertificateRequest {
                concrete_protocol_binding: None,
                abstract_protocol_binding: None,
                concrete: fsl_analyze::analyze::checked_subject(
                    &world.concrete_request(),
                    Vec::new(),
                )
                .expect("the native concrete subject"),
                refinement: fsl_replay::RefinementRead::name(&world.refinement()).to_owned(),
                abstract_initial: vec![world.abstract_initial()].into(),
            },
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        payload,
        &mut crate::route::TestRoot::new().exec(),
    )
}

fn settle(
    world: &World<'_>,
    outcome: SafetyOutcome,
) -> ModelCheckRecord<fsl_replay::ConcreteTransition> {
    let certified = SimulationCertificateRequest {
        concrete_protocol_binding: None,
        abstract_protocol_binding: None,
        concrete: fsl_analyze::analyze::checked_subject(&world.concrete_request(), Vec::new())
            .expect("the concrete input names its package"),
        refinement: fsl_replay::RefinementRead::name(&world.refinement()).to_owned(),
        abstract_initial: vec![world.abstract_initial()].into(),
    };
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission = crate::analyze_cli_support::output_admission_for_limits(&limits);
    settle_refinement_safety(
        outcome,
        &fsl_replay::RefinementReplayRequest {
            subject: certified,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds")
}

fn reproduced(
    world: &World<'_>,
    payload: &TemporalCounterexample<fsl_replay::ConcreteTransition>,
) -> RefinementFailure {
    match replay(world, payload).expect("the trace replays") {
        RefinementTraceSettlement::Reproduced { failure, .. } => failure,
        other => panic!("the failure reproduces: {other:?}"),
    }
}

fn history_row(unit: &Unit, field: &str) -> MappingRowRef {
    MappingRowRef::History {
        object_type: unit.concrete_key("Register"),
        field: field.to_owned(),
        operation: unit.concrete_key("Register/write"),
    }
}

fn register_key(unit: &Unit) -> ObjectKey {
    ObjectKey {
        population: unit.concrete_key("regs"),
        key: "r".to_owned(),
    }
}

/// The text of the concrete operation `name` of `Coin`.
fn coin_operation(unit: &Unit, name: &str) -> String {
    operation_identity_text(&unit.concrete_key(&format!("Coin/{name}"))).expect("a text")
}

/// The refinement of `Register` whose `last` row reads the post-state value,
/// which is not the value the abstract `prev` needs.
fn broken_last() -> String {
    register_history(
        "history Impl::Register.last : Int[0, 1] = 0 { on Impl::Register::write : self.value; }",
    )
}

/// FR-142-AC-4 (TC-547 step 4): `RegisterHistory` holds over 4 product
/// states, the (value, last) pairs, which a product keyed by the concrete
/// state alone would count as 2.
#[trace("TC-547", "FR-142-AC-4")]
#[test]
fn a_register_with_a_history_field_holds_over_four_product_states() {
    let unit = Unit::register();
    let SafetyOutcome::Holds { stats, .. } = run(&unit.world(&register_history(LAST))) else {
        panic!("the refinement holds");
    };
    assert_eq!(stats.product_states, 4);
}

/// FR-142-AC-4 (TC-547 step 4): the update `on write: self.value` gives the
/// post-state value where the abstract `prev` needs the pre-state's, so the
/// first `write(r, 1)` is rejected at its postcondition at position 1.
#[trace("TC-547", "FR-142-AC-4")]
#[test]
fn a_wrong_history_update_is_refuted_at_the_first_write() {
    let unit = Unit::register();
    let world = unit.world(&broken_last());
    let counterexample = violated(run(&world));
    assert_eq!(counterexample.prefix.len(), 1);
    let Some(RefinementFailure::AbstractStepRejected {
        position,
        transition,
        cause,
    }) = counterexample.refinement
    else {
        panic!("an abstract step is rejected");
    };
    assert_eq!((position, cause), (1, StepRejection::Postcondition));
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let abstracted = world.abstract_system(&mut ctx);
    let written = abstracted
        .expand_state(
            &world.abstract_state(&[("value", int(0)), ("prev", int(0))]),
            &mut ctx,
        )
        .expect("the state expands")
        .successors
        .into_iter()
        .find(|(_, reached)| {
            abstracted
                .state_key_of(reached.state(), &crate::route::TestRoot::new().exec())
                .expect("a key")
                .0
                == abstracted
                    .state_key_of(
                        &world.abstract_state(&[("value", int(1)), ("prev", int(0))]),
                        &crate::route::TestRoot::new().exec(),
                    )
                    .expect("a key")
                    .0
        })
        .expect("write(r, 1) reaches value 1")
        .0;
    assert_eq!(transition, written);
}

/// FR-142-AC-4 (TC-547 step 4) and FR-142-AC-8 (TC-554 step 3): a history
/// field `writes` that no row reads, whose second update leaves its type,
/// leaves the safety half `Undecided(MappingUndetermined)` naming `writes`.
#[trace("TC-547", "FR-142-AC-4")]
#[trace("TC-554", "FR-142-AC-8")]
#[test]
fn an_update_that_leaves_its_type_leaves_the_half_undecided() {
    let unit = Unit::register();
    let world = unit.world(&register_history(&format!("{LAST}\n{WRITES}")));
    let SafetyOutcome::Undecided {
        cause: SafetyUndecided::Undetermined(Undetermined::Mapping(undetermined)),
        ..
    } = run(&world)
    else {
        panic!("the half is undecided at the mapping");
    };
    assert_eq!(undetermined.row, history_row(&unit, "writes"));
    assert_eq!(undetermined.object, Some(register_key(&unit)));
}

/// FR-142-AC-8 (TC-554 step 3): the `inv` update `1 mod x + 1` is undefined
/// at `write(r, 0)`, so the half is refuted there: the prefix is
/// `write(r, 0)`, the failure is `Undefined{position: 1, row: inv}` and the
/// counterexample's kind names the update, the object and the cause.
#[trace("TC-554", "FR-142-AC-8")]
#[test]
fn an_undefined_history_update_refutes_at_its_step() {
    let unit = Unit::register();
    let world = unit.world(&register_history(&format!("{LAST}\n{INV}")));
    let counterexample = violated(run(&world));
    assert_eq!(counterexample.prefix.len(), 1);
    assert_eq!(
        counterexample.refinement,
        Some(RefinementFailure::Undefined {
            position: 1,
            row: history_row(&unit, "inv"),
        })
    );
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("an undefined evaluation: {:?}", counterexample.kind);
    };
    assert_eq!(evaluation.site.position, 1);
    assert_eq!(
        evaluation.site.locus,
        UndefinedLocus::Mapping(Box::new(MappingSite {
            row: history_row(&unit, "inv"),
            object: Some(register_key(&unit)),
        }))
    );
    assert_eq!(
        evaluation.cause,
        fsl_eval::temporal::UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
}

/// FR-142-AC-5 (TC-547 step 5): `Coin` with `side` hidden holds, since a
/// choice of `side` at `toss` that `reveal` later shows stays among the
/// candidates; with the row `side = self.face` it is refuted at the `reveal`
/// to `face = 1`, where `show` would have to change `side`.
#[trace("TC-547", "FR-142-AC-5")]
#[test]
fn a_hidden_side_holds_and_a_mapped_side_is_refuted() {
    let unit = Unit::coin(1);
    let SafetyOutcome::Holds { .. } = run(&unit.world(&coin_refines(""))) else {
        panic!("the refinement holds with side hidden");
    };
    let world = unit.world(&coin_refines("side = self.face;"));
    let counterexample = violated(run(&world));
    let operations: Vec<&str> = counterexample
        .prefix
        .iter()
        .map(|step| {
            step.transition
                .application()
                .expect("model step")
                .operation()
        })
        .collect();
    assert_eq!(
        operations,
        [
            coin_operation(&unit, "toss"),
            coin_operation(&unit, "reveal")
        ]
    );
    let Some(RefinementFailure::AbstractStepRejected {
        position,
        transition,
        cause: StepRejection::Frame { .. },
    }) = counterexample.refinement
    else {
        panic!(
            "the frame rejects the step: {:?}",
            counterexample.refinement
        );
    };
    assert_eq!(position, 2);
    assert_eq!(
        transition.operation(),
        operation_identity_text(&unit.abstract_key("Coin/show")).expect("a text")
    );
}

/// FR-145-AC-1 (TC-550 step 1): the counterexamples of a wrong history
/// update and of the `Coin` frame failure each reproduce.
#[trace("TC-550", "FR-145-AC-1")]
#[test]
fn a_history_and_a_hidden_field_counterexample_replay() {
    let unit = Unit::register();
    let world = unit.world(&broken_last());
    let payload = violated(run(&world));
    assert_eq!(reproduced(&world, &payload), payload.refinement.unwrap());

    let unit = Unit::coin(1);
    let world = unit.world(&coin_refines("side = self.face;"));
    let payload = violated(run(&world));
    assert_eq!(reproduced(&world, &payload), payload.refinement.unwrap());
}

/// FR-145-AC-5 (TC-554 step 4): the `inv` counterexample replays to
/// `reproduced-with-evaluated-witness`; the same payload with its cause
/// changed to `precondition-false` settles `inconclusive`, `ReplayParity`.
#[trace("TC-554", "FR-145-AC-5")]
#[test]
fn an_undefined_update_replays_and_a_changed_cause_disagrees() {
    let unit = Unit::register();
    let world = unit.world(&register_history(&format!("{LAST}\n{INV}")));
    let payload = violated(run(&world));
    assert_eq!(
        reproduced(&world, &payload),
        payload.refinement.clone().unwrap()
    );

    let mut changed = payload;
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &mut changed.kind else {
        panic!("an undefined evaluation");
    };
    evaluation.cause = fsl_eval::temporal::UndefinedCause::Family(UndefinedRecord {
        reason: UndefinedReason::PreconditionFalse,
        fields: std::collections::BTreeMap::new(),
    });
    assert!(matches!(
        replay(&world, &changed).expect("the trace replays"),
        RefinementTraceSettlement::Inconclusive(_)
    ));
}

/// FR-144-AC-3 (TC-549 step 3): the `writes` variant settles
/// `inconclusive`, `unsettled`, `Inconclusive(MappingUndetermined)`; the
/// `inv` variant settles `refuted`, `decisive-counterexample`, after FR-145's
/// replay reproduces it.
#[trace("TC-549", "FR-144-AC-3")]
#[test]
fn history_failures_settle_as_their_kind_says() {
    let unit = Unit::register();
    let world = unit.world(&register_history(&format!("{LAST}\n{WRITES}")));
    let record = settle(&world, run(&world));
    assert!(matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::MappingUndetermined)
    ));
    assert_eq!(record.basis(), SettlementBasis::Unsettled);
    assert_eq!(record.label(), ResultLabel::Inconclusive);

    let world = unit.world(&register_history(&format!("{LAST}\n{INV}")));
    let record = settle(&world, run(&world));
    assert!(matches!(record.value(), TerminalValue::Refuted));
    assert_eq!(record.basis(), SettlementBasis::DecisiveCounterexample);
    assert!(matches!(
        record.counterexample().map(|payload| &payload.kind),
        Some(CounterexampleKind::UndefinedEvaluation(_))
    ));
}

/// FR-142 (TC-547): the product key holds the history values. A field no
/// row reads (`parity`) still separates product states that map to one
/// abstract state: the (value, last) pairs are 4 and with `parity` the
/// reachable (value, last, parity) triples are 8.
#[trace("TC-547")]
#[test]
fn the_product_key_holds_the_history_values() {
    let unit = Unit::register();
    let world = unit.world(&register_history(&format!("{LAST}\n{PARITY}")));
    let SafetyOutcome::Holds { stats, .. } = run(&world) else {
        panic!("the refinement holds");
    };
    assert_eq!(stats.product_states, 8);
}

/// FR-142 (TC-547): the product key holds the candidate set. `toss` and
/// `tossZero` reach one concrete state, with the candidates `side` 0 and 1
/// after the first and `side` 0 after the second, so the product has three
/// states within one step and not two.
#[trace("TC-547")]
#[test]
fn the_product_key_holds_the_candidate_set() {
    let unit = Unit::coin_extended();
    let world = unit.world(&coin_refines_extended(""));
    let RefinementOutcome { safety, .. } = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            max_depth: Some(1),
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the refinement is checked");
    let SafetyOutcome::BoundReached { stats, .. } = safety else {
        panic!("the horizon is reached: {safety:?}");
    };
    assert_eq!(stats.product_states, 3);
}

/// FR-149 (TC-556): a certified position carries its history values, so two
/// product states that differ only in history are two positions. A
/// certificate that lists the first variant twice, in place of the second,
/// is rejected, as the one lacking a variant is not the relation EN-1 found.
#[trace("TC-556", "FR-149-AC-11")]
#[test]
fn a_certificate_position_carries_its_history() {
    let unit = Unit::register();
    let world = unit.world(&register_history(&format!("{LAST}\n{PARITY}")));
    let SafetyOutcome::Holds { certificate, .. } = run(&world) else {
        panic!("the refinement holds");
    };
    let request = SimulationCertificateRequest {
        concrete_protocol_binding: None,
        abstract_protocol_binding: None,
        concrete: fsl_analyze::analyze::checked_subject(&world.concrete_request(), Vec::new())
            .expect("the concrete input names its package"),
        refinement: fsl_replay::RefinementRead::name(&world.refinement()).to_owned(),
        abstract_initial: vec![world.abstract_initial()].into(),
    };
    let check = |certificate: &fsl_replay::SimulationCertificate| {
        check_simulation_certificate(
            &request,
            certificate,
            &ModelCheckLimits::default(),
            &mut TestRoot::new().exec(),
        )
        .expect("the certificate is checked")
    };
    assert!(
        matches!(check(&certificate), TemporalCertificateCheck::Accepted),
        "the found relation is accepted"
    );
    let positions = &certificate.positions;
    let (first, second) = (0..positions.len())
        .flat_map(|i| (0..positions.len()).map(move |j| (i, j)))
        .find(|(i, j)| {
            positions[*i].concrete == positions[*j].concrete
                && positions[*i].abstract_states == positions[*j].abstract_states
                && positions[*i].history != positions[*j].history
        })
        .expect("two positions differ only in history");
    let mut lacking = *certificate.clone();
    lacking.positions[second].history = lacking.positions[first].history.clone();
    let TemporalCertificateCheck::Rejected(rejection) = check(&lacking) else {
        panic!("a certificate without the second variant is rejected");
    };
    assert_eq!(rejection.rule, fsl_replay::CertificateRule::PostDiffers);
    let fsl_replay::CertificateLocus::SimulationStep {
        position,
        edge: Some(edge),
        verdict: None,
    } = &rejection.at
    else {
        panic!(
            "history omission is located at a simulation edge: {:?}",
            rejection.at
        );
    };
    let position = usize::try_from(*position).expect("a position index fits usize");
    let edge = usize::try_from(*edge).expect("an edge index fits usize");
    assert!(position < certificate.positions.len());
    assert!(edge < certificate.successors[position].len());
}

/// "Request item", FR-144: with no abstract subject the hidden `side`
/// ranges over the values the abstract constraint admits, so one concrete
/// coin gives one abstract initial state for each `side`, and the refinement
/// holds for every one of them; the mapped `side` row fixes it to a single
/// state and is refuted as before.
#[trace("TC-1590")]
#[test]
fn a_hidden_side_ranges_over_the_abstract_initial_states_the_mapping_leaves_open() {
    let unit = Unit::coin(1);
    let hidden = unit.world(&coin_refines(""));
    let systems = open_systems(
        &hidden.refinement(),
        &hidden.concrete_request(),
        hidden.package(),
        fsl_replay::AbstractInitial::Mapped,
        &mut TestRoot::new().exec(),
        hidden.package(),
        fsl_replay::AbstractInitial::Mapped,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subjects open");
    assert_eq!(
        systems
            .abstract_system
            .initial_states(&crate::route::TestRoot::new().exec())
            .expect("the fixture native initial domain constructs")
            .len(),
        2
    );
    let RefinementOutcome { safety, .. } = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &hidden.refinement(),
            concrete: ModelSubject {
                simulation: hidden.concrete_request(),
                proof_bounds: Vec::new(),
            },
            abstract_package: hidden.package(),
            abstract_initial: fsl_replay::AbstractInitial::Mapped,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the refinement is checked");
    assert!(matches!(safety, SafetyOutcome::Holds { .. }), "{safety:?}");
}

/// "Request item", FSpec FR-378: the abstract initial states the
/// mapping leaves open count against `max_candidates`, one budget across the
/// whole opening, so a bound below the `side` assignments stops the run
/// `resource-incomplete` naming `max_candidates` and its setting, not
/// `declined`.
#[trace("TC-1590")]
#[test]
fn the_open_field_assignments_count_against_the_candidate_bound() {
    let unit = Unit::coin(1);
    let world = unit.world(&coin_refines(""));
    let mut concrete = world.concrete_request();
    concrete.limits.expansion = fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 };
    let RefinementOutcome { safety, liveness } = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: concrete,
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: fsl_replay::AbstractInitial::Mapped,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the stop is an outcome, not a refusal");
    assert!(liveness.is_none());
    let SafetyOutcome::Stopped {
        cause,
        limit: Some(reached),
        ..
    } = safety
    else {
        panic!("the opening stops on the candidate bound: {safety:?}");
    };
    assert!(matches!(
        cause,
        fsl_replay::IncompleteCause::ResourceExhausted
    ));
    assert_eq!(reached.limit, fsl_replay::ModelCheckLimit::MaxCandidates);
    assert_eq!(reached.value, 1);
    assert_eq!(reached.limit.setting(), "expansion.max_candidates");
}
