// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-145 (TC-550) and FR-144 (TC-549, TC-555): a refinement counterexample
//! replays by re-executing its prefix and rerunning the step check, and the
//! safety half settles as a terminal record from the outcome and the replay.

mod false_claim;

use crate::route::TestRoot;
use filament_exact::{FieldValue, UnionMember, UnionValue, Value, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
use fsl_analyze::model_check::{check_refinement, RefinementCheckRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{operation_identity_text, ModelSimulationRequest, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_package::CheckedPackage;
use fsl_replay::refinement::{abstract_classes, open_systems};
use fsl_replay::{
    replay_refinement_trace, settle_refinement, settle_refinement_refusal,
    settle_refinement_safety, Certification, ClosureRule, ClosureStutter, ConcreteTransition,
    CounterexampleKind, Execution, IncompleteCause, InconclusiveCause, Lasso, LivenessHalf,
    ModelCheckLimit, ModelCheckLimits, ModelCheckOutcome, ModelCheckRecord, ModelStep,
    ModelTraceRefusal, ProofBasis, RefinementFailure, RefinementOutcome, RefinementRecord,
    RefinementTraceSettlement, ReplayRefusal, ResultLabel, RunStats, SafetyOutcome,
    SafetyUndecided, SettlementBasis, SimulationCertificateRequest, StepSite,
    TemporalCounterexample, TerminalValue, UnavailabilityCause, UndecidedCause,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::FixtureCheckedCopy};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;

use crate::refinement_aux::{
    halting_refinement, hidden_register_history, int, pair_refinement, probe_contracts,
    probe_refinement, register_history_ensured, Shape as AuxShape, Unit, World as AuxWorld, NEVER,
};
use crate::refinement_fixture::{
    cas_refines_counter, divergence_refinement, key, lost_update_refinement, mutated, spec_state,
    Variant, World, CAS,
};
use crate::ring_world::{
    key as ring_key, ring_is_queue, RingWorld, Variant as RingVariant, QUEUE as RING_QUEUE, RING,
};

/// What a replay or a settlement needs of a world.
struct Subject<'w> {
    refinement: fsl_replay::SourceRefinement<'w>,
    package: &'w CheckedPackage,
    concrete: ModelSimulationRequest<'w>,
    abstract_initials: Vec<DocumentRef>,
}

fn cas(world: &World) -> Subject<'_> {
    Subject {
        refinement: world.refinement(),
        package: world.package(),
        concrete: world.concrete_request(),
        abstract_initials: vec![world.abstract_initial()],
    }
}

fn ring(world: &RingWorld) -> Subject<'_> {
    Subject {
        refinement: world.refinement(),
        package: world.package(),
        concrete: world.concrete_request(),
        abstract_initials: vec![world.abstract_initial()],
    }
}

fn aux<'w>(world: &'w AuxWorld<'_>) -> Subject<'w> {
    Subject {
        refinement: world.refinement(),
        package: world.package(),
        concrete: world.concrete_request(),
        abstract_initials: world.abstract_initials(),
    }
}

fn check(subject: &Subject<'_>) -> SafetyOutcome {
    outcome(subject).safety
}

fn outcome(subject: &Subject<'_>) -> RefinementOutcome {
    check_refinement(request(subject), &mut TestRoot::new().exec())
        .expect("the refinement is checked")
}

fn request<'a>(subject: &'a Subject<'_>) -> RefinementCheckRequest<'a> {
    RefinementCheckRequest {
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        refinement: &subject.refinement,
        concrete: ModelSubject {
            simulation: subject.concrete.clone(),
            proof_bounds: Vec::new(),
        },
        abstract_package: subject.package,
        abstract_initial: subject.abstract_initials.clone().into(),
        concrete_protocol_binding: None,
        abstract_protocol_binding: None,
        max_depth: None,
        limits: ModelCheckLimits::default(),
        retained: None,
    }
}

fn counterexample(outcome: SafetyOutcome) -> TemporalCounterexample<ConcreteTransition> {
    let SafetyOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the refinement is violated: {outcome:?}");
    };
    *counterexample
}

fn counterexample_ref(outcome: &SafetyOutcome) -> &TemporalCounterexample<ConcreteTransition> {
    let SafetyOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the refinement is violated: {outcome:?}");
    };
    counterexample
}

fn replay(
    subject: &Subject<'_>,
    payload: &TemporalCounterexample<ConcreteTransition>,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    replay_refinement_trace(
        &fsl_replay::RefinementReplayRequest {
            subject: certified(subject),
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        payload,
        &mut TestRoot::new().exec(),
    )
}

fn settle(subject: &Subject<'_>, outcome: SafetyOutcome) -> ModelCheckRecord<ConcreteTransition> {
    let limits = ModelCheckLimits::default();
    let analyze_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&analyze_limits);
    settle_refinement_safety(
        outcome,
        &fsl_replay::RefinementReplayRequest {
            subject: certified(subject),
            limits,
            retained: None,
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds")
}

fn certified<'w>(subject: &Subject<'w>) -> SimulationCertificateRequest<'w> {
    SimulationCertificateRequest {
        concrete: fsl_analyze::analyze::checked_subject(&subject.concrete, Vec::new())
            .expect("the concrete input names its package"),
        refinement: fsl_replay::RefinementRead::name(&subject.refinement).to_owned(),
        abstract_initial: subject.abstract_initials.clone().into(),
        concrete_protocol_binding: None,
        abstract_protocol_binding: None,
    }
}

fn reproduced(
    settlement: Result<RefinementTraceSettlement, ReplayRefusal>,
) -> (RefinementFailure, usize) {
    match settlement.expect("the trace replays") {
        RefinementTraceSettlement::Reproduced { failure, mapped } => (failure, mapped.len()),
        other => panic!("the failure reproduces: {other:?}"),
    }
}

/// TC-550 step 1: the lost-update counterexample replays,
/// recomputing the mapped values 0, 0, 0, 1, 1, to the recorded
/// `AbstractStepRejected{position: 4, ..}`.
#[trace("TC-550", "FR-145-AC-1")]
#[test]
fn the_lost_update_counterexample_replays_with_its_mapped_values() {
    let world = World::with(Variant::LOST_UPDATE, &lost_update_refinement());
    let subject = cas(&world);
    let payload = counterexample(check(&subject));
    let RefinementTraceSettlement::Reproduced { failure, mapped } =
        replay(&subject, &payload).expect("the trace replays")
    else {
        panic!("the failure reproduces");
    };
    assert_eq!(Some(failure), payload.refinement);
    let root = TestRoot::new();
    let mut exec = root.exec();
    let systems = open_systems(
        &subject.refinement,
        &subject.concrete,
        subject.package,
        subject.abstract_initials.clone(),
        &mut exec,
    )
    .expect("the subjects open");
    let keys: Vec<Vec<u8>> = mapped
        .iter()
        .map(|state| {
            systems
                .abstract_system
                .state_key_of(state, &exec)
                .expect("a key")
                .0
        })
        .collect();
    let expected: Vec<Vec<u8>> = [0, 0, 0, 1, 1]
        .iter()
        .map(|value| {
            systems
                .abstract_system
                .state_key_of(&spec_state(*value), &exec)
                .expect("a key")
                .0
        })
        .collect();
    assert_eq!(keys, expected);
}

/// TC-550 step 1): the `InitialNotAbstract` and
/// `StutterChanged` counterexamples each reproduce.
#[trace("TC-550", "FR-145-AC-1")]
#[test]
fn the_initial_and_stutter_counterexamples_replay() {
    let initial = World::with(
        Variant {
            concrete_value: 1,
            ..Variant::CAS
        },
        &cas_refines_counter(),
    );
    let subject = cas(&initial);
    let payload = counterexample(check(&subject));
    assert_eq!(
        reproduced(replay(&subject, &payload)).0,
        RefinementFailure::InitialNotAbstract { initial: 0 }
    );
    assert_native_mapped_finding(&subject, &payload);

    let stutter = World::new(&mutated(
        &cas_refines_counter(),
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitA -> stutter;",
    ));
    let subject = cas(&stutter);
    let payload = counterexample(check(&subject));
    assert_eq!(
        reproduced(replay(&subject, &payload)).0,
        RefinementFailure::StutterChanged { position: 2 }
    );
    assert_native_mapped_finding(&subject, &payload);
}

fn assert_native_mapped_finding(
    subject: &Subject<'_>,
    payload: &TemporalCounterexample<ConcreteTransition>,
) {
    use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};

    let RefinementTraceSettlement::Reproduced { mapped: expected, .. } =
        replay(subject, payload).expect("the reference replays")
    else {
        panic!("the reference must reproduce the mapped finding");
    };
    let mut visited = false;
    let mut accounting = ItemAccounting::new(fsl_replay::RequestIndex::new(0), AccountingSettlement::Result);
    let outcome = fsl_engine_explicit::model_check::check_refinement_projecting(
        request(subject),
        fsl_foundation::evidence::EvidenceMode::Off,
        |_, abstract_system, found, mapped, exec| {
            assert!(!visited);
            visited = true;
            assert_eq!(found, payload);
            assert_eq!(mapped.len(), expected.len());
            for (native, replayed) in mapped.iter().zip(&expected) {
                let (_, native) = abstract_system.state_key_of(native, exec).expect("native mapped key");
                let (_, replayed) = abstract_system.state_key_of(replayed, exec).expect("replayed mapped key");
                assert_eq!(native, replayed);
            }
        },
        None,
        &mut accounting,
        &mut TestRoot::new().exec(),
    )
    .expect("the native search completes");
    assert!(visited);
    let settled = fsl_replay::settle_refinement_native_safety_finding(
        outcome, &ModelCheckLimits::default(),
    )
    .expect("the native safety finding settles");
    assert_eq!(settled.record.finding(), Some(payload));
    assert!(!settled.record.evidence_checked());
    assert!(settled.replay_settlement.is_none());
}

/// TC-550 step 3): the lost-update counterexample with its
/// recorded failure changed to position 3 settles `inconclusive`,
/// `ReplayParity`.
#[trace("TC-550", "FR-145-AC-10")]
#[test]
fn a_failure_recorded_at_another_position_disagrees() {
    let world = World::with(Variant::LOST_UPDATE, &lost_update_refinement());
    let subject = cas(&world);
    let mut payload = counterexample(check(&subject));
    let Some(RefinementFailure::AbstractStepRejected {
        transition, cause, ..
    }) = payload.refinement.clone()
    else {
        panic!("an abstract step is rejected");
    };
    payload.refinement = Some(RefinementFailure::AbstractStepRejected {
        position: 3,
        transition,
        cause,
    });
    assert!(matches!(
        replay(&subject, &payload).expect("the trace replays"),
        RefinementTraceSettlement::Inconclusive(fsl_replay::DisagreementCause::Failure {
            expected, recomputed
        }) if expected.failure.position() == Some(3) && recomputed.failure.position() == Some(4)
    ));
}

/// TC-550 step 4): a counterexample whose initial index is out
/// of range, whose step is not enabled or whose post-state key differs
/// refuses with no result, and replaying one counterexample twice gives
/// equal results.
#[trace("TC-550")]
#[test]
fn a_counterexample_that_does_not_re_execute_refuses() {
    let world = World::with(Variant::LOST_UPDATE, &lost_update_refinement());
    let subject = cas(&world);
    let payload = counterexample(check(&subject));
    assert_eq!(
        format!("{:?}", replay(&subject, &payload)),
        format!("{:?}", replay(&subject, &payload))
    );

    let mut moved = payload.fixture_copy();
    moved.initial_state = 1;
    assert!(matches!(
        replay(&subject, &moved),
        Err(ReplayRefusal::ModelTrace(refusal)) if matches!(*refusal, ModelTraceRefusal::InitialState { .. })
    ));
    let mut disabled = payload.fixture_copy();
    disabled.prefix[1].transition = disabled.prefix[0].transition.clone();
    assert!(matches!(
        replay(&subject, &disabled),
        Err(ReplayRefusal::ModelTrace(refusal)) if matches!(*refusal, ModelTraceRefusal::NotEnabled { .. })
    ));
    let mut altered = payload;
    altered.prefix[0].post_state = altered.prefix[1].post_state.clone();
    assert!(matches!(
        replay(&subject, &altered),
        Err(ReplayRefusal::ModelTrace(refusal)) if matches!(*refusal, ModelTraceRefusal::PostState { .. })
    ));
}

/// FR-128-AC-11: the refinement alphabet has no closure step, so a listed
/// one refuses at its `/transition/type` through the refinement entry
/// before any step is re-executed: the same payload with the step removed
/// and an out-of-range initial state refuses on that state instead.
#[trace("TC-523", "FR-128-AC-11")]
#[test]
fn a_refinement_subject_refuses_a_closure_step_before_executing_the_prefix() {
    let world = World::with(Variant::LOST_UPDATE, &lost_update_refinement());
    let subject = cas(&world);
    let mut payload = counterexample(check(&subject));
    payload.initial_state = 99;
    assert!(matches!(
        replay(&subject, &payload),
        Err(ReplayRefusal::ModelTrace(refusal)) if matches!(*refusal, ModelTraceRefusal::InitialState { .. })
    ));
    payload.closure_stutters = vec![ClosureStutter {
        site: StepSite::Prefix(0),
        post_state: payload.prefix[0].post_state.clone(),
        delay: None,
    }];
    let Err(ReplayRefusal::ModelTrace(refusal)) = replay(&subject, &payload) else {
        panic!("a refinement subject refuses the closure step");
    };
    assert_eq!(
        *refusal,
        ModelTraceRefusal::ClosureStutter {
            pointer: "/prefix/0/transition/type".to_owned(),
            rule: ClosureRule::Alphabet,
        }
    );
}

/// FR-145 (TC-550): a payload that names no refinement failure is bad input,
/// refused `invalid_runtime_input`/`invalid-value`, not a fault.
#[trace("TC-550")]
#[test]
fn a_payload_with_no_refinement_failure_is_refused() {
    let world = World::with(Variant::LOST_UPDATE, &lost_update_refinement());
    let subject = cas(&world);
    let mut payload = counterexample(check(&subject));
    payload.refinement = None;
    assert!(matches!(
        replay(&subject, &payload),
        Err(ReplayRefusal::ModelTrace(refusal)) if matches!(*refusal, ModelTraceRefusal::NoRefinementFailure)
    ));
}

/// TC-549 step 3 and FR-144-AC-6 (TC-555 step 3): a violated
/// half settles `refuted` through its replay, for a failed step and for an
/// undefined mapping row, carrying the counterexample.
#[trace("TC-549")]
#[trace("TC-555", "FR-144-AC-6")]
#[test]
fn a_violated_half_settles_refuted_once_it_replays() {
    let world = World::with(Variant::LOST_UPDATE, &lost_update_refinement());
    let subject = cas(&world);
    let record = settle(&subject, check(&subject));
    assert!(matches!(record.value(), TerminalValue::Refuted));
    assert_eq!(record.basis(), SettlementBasis::DecisiveCounterexample);
    assert!(record.counterexample().is_some());

    let only = RingWorld::variant(RingVariant {
        only_ring: true,
        ..RingVariant::default()
    });
    let subject = ring(&only);
    let outcome = check(&subject);
    let record = settle(&subject, outcome);
    assert!(matches!(record.value(), TerminalValue::Refuted));
    let Some(counterexample) = record.into_counterexample() else {
        panic!("a refutation carries its counterexample");
    };
    assert!(matches!(
        counterexample.kind,
        CounterexampleKind::UndefinedEvaluation(_)
    ));
}

/// FR-144-AC-6 (TC-555 step 3): an undefined step-row argument settles
/// `refuted`, `decisive-counterexample`, once FR-145's replay reproduces it.
#[trace("TC-555", "FR-144-AC-6")]
#[test]
fn an_undefined_step_row_argument_settles_refuted_once_it_replays() {
    let items = "items = seq(i in 0 .. self.size - 1: only(s in R::slots where s.ring = self and s.index + 0 = (self.head + i) mod 2: s.value));";
    let refinement = format!(
        "function g using v(i: Int[0, 1]): Int[0, 1] pure {{ if 1 mod i = 0 then 0 else 1 }}\n{}",
        ring_is_queue(items).replace("enq(self.ring, x)", "enq(self.ring, g(self.index))")
    );
    let world = RingWorld::with_mode(CheckMode::Kernel, RingVariant::default(), &refinement);
    let subject = ring(&world);
    let outcome = check(&subject);
    let record = settle(&subject, outcome);
    assert!(matches!(record.value(), TerminalValue::Refuted));
    assert_eq!(record.basis(), SettlementBasis::DecisiveCounterexample);
}

/// FR-144-AC-4 (TC-549 step 4): a counterexample whose recorded failure was
/// changed settles `inconclusive`, `ReplayParity`, never `refuted`; one with
/// an `initial` index its subject does not have settles `inconclusive`,
/// `ReplayRefused`.
#[trace("TC-549", "FR-144-AC-4", "FR-145-AC-10")]
#[test]
fn a_counterexample_that_replay_does_not_reproduce_never_settles_refuted() {
    let world = World::with(Variant::LOST_UPDATE, &lost_update_refinement());
    let subject = cas(&world);
    let outcome = check(&subject);
    let SafetyOutcome::Violated {
        counterexample: payload,
        stats,
    } = outcome
    else {
        panic!("the refinement is violated");
    };
    let mut edited = payload.as_ref().fixture_copy();
    edited.refinement = Some(RefinementFailure::NoAbstractMatch { position: 4 });
    let record = settle(
        &subject,
        SafetyOutcome::Violated {
            counterexample: Box::new(edited),
            stats,
        },
    );
    assert!(matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::RetainedRefinementReplayParity(source))
            if matches!(source.cause(), fsl_replay::DisagreementCause::Failure { expected, recomputed }
                if expected.failure == (RefinementFailure::NoAbstractMatch { position: 4 })
                    && Some(&recomputed.failure) == payload.refinement.as_ref())
    ));
    assert_eq!(record.label(), ResultLabel::Inconclusive);

    let mut moved = *payload;
    moved.initial_state = 1;
    let record = settle(
        &subject,
        SafetyOutcome::Violated {
            counterexample: Box::new(moved),
            stats,
        },
    );
    assert!(matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(_))
    ));
}

/// FR-144-AC-6 (TC-555 step 3): a fault settles `failed`.
#[trace("TC-555", "FR-144-AC-6")]
#[trace("TC-555", "FR-141-AC-8")]
#[test]
fn a_fault_settles_failed() {
    let world = RingWorld::new();
    let subject = ring(&world);

    let faulted = SafetyOutcome::Fault {
        fault: InternalFault::new("refinement-step", "mapping-evaluation"),
        stats: RunStats::default(),
    };
    let record = settle(&subject, faulted);
    assert!(matches!(record.value(), TerminalValue::Failed));
    assert_eq!(record.label(), ResultLabel::Failed);
}

fn settle_item(subject: &Subject<'_>, outcome: RefinementOutcome) -> RefinementRecord {
    let limits = ModelCheckLimits::default();
    let analyze_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&analyze_limits);
    settle_refinement(
        outcome,
        &fsl_replay::RefinementReplayRequest {
            subject: certified(subject),
            limits,
            retained: None,
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds")
}

#[test]
#[trace("FR-144-AC-12", "FR-145-AC-10", "FR-630-AC-14")]
fn protocol_refinement_replay_disagreement_retains_target_assumptions_and_failures() {
    use crate::refinement_certificate::{protocol_outcome, protocol_request, protocol_world};
    let world = protocol_world(1);
    let mut safety = protocol_outcome(&world);
    let SafetyOutcome::Violated { counterexample, .. } = &mut safety else {
        panic!("a mapped value of one differs from the abstract initial zero");
    };
    let actual = RefinementFailure::InitialNotAbstract { initial: 0 };
    assert_eq!(counterexample.refinement.as_ref(), Some(&actual));
    let fairness = counterexample.fairness.clone();
    let claimed = RefinementFailure::StutterChanged { position: 1 };
    counterexample.refinement = Some(claimed.clone());
    let root = TestRoot::new();
    let request = fsl_replay::RefinementReplayRequest {
        subject: protocol_request(&world),
        limits: ModelCheckLimits::default(),
        retained: None,
    };
    let mut owner = crate::analyze_cli_support::output_admission_for_limits(
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
    );
    let record = settle_refinement(
        RefinementOutcome {
            safety,
            liveness: None,
        },
        &request,
        &mut owner,
        &mut root.exec(),
    )
    .expect("the original settlement is retained");
    assert_eq!(record.record.label(), ResultLabel::Inconclusive);
    assert!(record.record.counterexample().is_none());
    let retained = record.replay_settlement.expect("an actual replay");
    assert_eq!(retained.fairness, fairness);
    let RefinementTraceSettlement::Inconclusive(fsl_replay::DisagreementCause::Failure {
        expected,
        recomputed,
    }) = retained.borrowed_settlement()
    else {
        panic!("the two different failures must be retained");
    };
    assert_eq!(expected.failure, claimed);
    assert_eq!(recomputed.failure, actual);
    let projected = fsl_replay::outcome::RefinementReplayOutput::from_settlement(
        &request.subject.refinement,
        retained.borrowed_settlement(),
    )
    .unwrap()
    .replay_row()
    .unwrap();
    assert_eq!(projected["target"]["refinement"], "TransferRefinesCounter");
    assert_eq!(projected["disagreement"]["expected"]["position"], "1");
    assert_eq!(projected["disagreement"]["recomputed"]["initial"], "0");
}

/// The lasso the liveness half of `outcome` refutes with.
fn lasso(outcome: RefinementOutcome) -> TemporalCounterexample<ConcreteTransition> {
    let Some(LivenessHalf::Checked(ModelCheckOutcome::Violated { counterexample, .. })) =
        outcome.liveness
    else {
        panic!("the liveness half is violated: {:?}", outcome.liveness);
    };
    *counterexample
}

/// FR-145-AC-2 (TC-550 step 2): the divergence lasso reproduces
/// `Divergence{inc}`, the terminal-stutter lasso of `Halting` reproduces
/// `Divergence`, and the lasso of `Pair` reproduces `AbstractUnfair{flipB}`.
#[trace("TC-550", "FR-145-AC-2")]
#[test]
fn the_divergence_terminal_stutter_and_pair_lassos_replay() {
    let world = World::new(&divergence_refinement());
    let subject = cas(&world);
    let payload = lasso(outcome(&subject));
    let (failure, positions) = reproduced(replay(&subject, &payload));
    assert!(
        matches!(&failure, RefinementFailure::Divergence { constraint: Some(constraint), .. }
        if constraint.operation().name() == "inc")
    );
    assert_eq!(Some(failure), payload.refinement);
    assert_eq!(positions, payload.prefix.len() + 1);

    let unit = Unit::halting(1, "");
    let world = unit.world(&halting_refinement(true));
    let subject = aux(&world);
    let payload = lasso(outcome(&subject));
    assert_eq!(
        payload.lasso,
        Some(Lasso {
            entry: 1,
            terminal_stutter: true,
            terminal_stutter_delay: None,
        })
    );
    let (failure, positions) = reproduced(replay(&subject, &payload));
    assert!(matches!(failure, RefinementFailure::Divergence { .. }));
    assert_eq!(positions, 2);

    let unit = Unit::pair();
    let world = unit.world(&pair_refinement(&["flipA"]));
    let subject = aux(&world);
    let payload = lasso(outcome(&subject));
    let (failure, positions) = reproduced(replay(&subject, &payload));
    assert!(
        matches!(&failure, RefinementFailure::AbstractUnfair { constraint }
        if constraint.operation().name() == "flipB")
    );
    assert_eq!(Some(failure), payload.refinement);
    assert_eq!(positions, 3);
}

/// FR-145-AC-3 (TC-550 step 3): a lasso whose recorded failure is the other
/// liveness kind settles `inconclusive` (`ReplayParity` once settled), and
/// the divergence lasso replayed against `CasRefinesCounter`'s `F_C` is
/// refused as unfair, since `beginA` is enabled at its state and never taken.
#[trace("TC-550", "FR-145-AC-3", "FR-145-AC-10")]
#[test]
fn a_lasso_of_another_kind_disagrees_and_an_unfair_lasso_is_refused() {
    let world = World::new(&divergence_refinement());
    let subject = cas(&world);
    let payload = lasso(outcome(&subject));
    let Some(RefinementFailure::Divergence {
        constraint: Some(constraint),
        ..
    }) = payload.refinement.clone()
    else {
        panic!("a divergence");
    };
    let mut unfair = payload.fixture_copy();
    unfair.refinement = Some(RefinementFailure::AbstractUnfair {
        constraint: constraint.clone(),
    });
    assert!(matches!(
        replay(&subject, &unfair),
        Ok(RefinementTraceSettlement::Inconclusive(fsl_replay::DisagreementCause::Failure {
            expected, recomputed
        })) if Some(&expected.failure) == unfair.refinement.as_ref()
            && Some(&recomputed.failure) == payload.refinement.as_ref()
    ));
    let settled = settle_item(
        &subject,
        RefinementOutcome {
            safety: check(&subject),
            liveness: Some(LivenessHalf::Checked(ModelCheckOutcome::Violated {
                counterexample: Box::new(unfair),
                stats: RunStats::default(),
            })),
        },
    );
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::RetainedRefinementReplayParity(_))
    ));
    assert!(matches!(
        (settled.liveness(), settled.record.value()),
        (
            Some(TerminalValue::Inconclusive(
                InconclusiveCause::RetainedRefinementReplayParity(_)
            )),
            TerminalValue::Inconclusive(InconclusiveCause::RetainedRefinementReplayParity(_))
        )
    ));

    let fair = World::new(&cas_refines_counter());
    let Err(ReplayRefusal::UnfairLasso { constraint }) = replay(&cas(&fair), &payload) else {
        panic!("the lasso is unfair under CasRefinesCounter's F_C");
    };
    assert_eq!(constraint.operation().name(), "beginA");

    let unit = Unit::pair();
    let world = unit.world(&pair_refinement(&["flipA"]));
    let subject = aux(&world);
    let mut divergent = lasso(outcome(&subject));
    let Some(RefinementFailure::AbstractUnfair { constraint }) = divergent.refinement.clone()
    else {
        panic!("an abstract unfairness");
    };
    divergent.refinement = Some(RefinementFailure::Divergence {
        constraint: Some(constraint),
        protocol_class: None,
    });
    assert!(matches!(
        replay(&subject, &divergent),
        Ok(RefinementTraceSettlement::Inconclusive(_))
    ));
}

/// The lasso over `RegisterHistory` with `ensure fair weak
/// Spec::Register::write` of FR-145-AC-4: the stem and the loop are both
/// `write(r, 1)`, so the loop returns to its entry concrete state with `last`
/// 0 at the entry and 1 at its end.
fn drifting_lasso(world: &AuxWorld<'_>) -> TemporalCounterexample<ConcreteTransition> {
    use fsl_eval::simulation::TransitionSystem;

    let system = world.concrete_system(&mut crate::route::TestRoot::new().exec());
    let root = TestRoot::new();
    let mut exec = root.exec();
    let one = system
        .state_key_of(&world.concrete_state(&[("value", int(1))]), &exec)
        .expect("a key")
        .0;
    let mut state = system
        .initial_states(&exec)
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let mut prefix = Vec::new();
    for _ in 0..2 {
        let expansion = system
            .successors(&state, &mut exec)
            .expect("the state expands");
        let (transition, next) = expansion
            .successors
            .into_iter()
            .find(|(_, next)| {
                system
                    .state_key(
                        next,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &exec,
                    )
                    .expect("a key")
                    .0
                    == one
            })
            .expect("write(r, 1)");
        prefix.push(ModelStep {
            transition: ConcreteTransition::Model(transition),
            post_state: system
                .state_key(
                    &next,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &exec,
                )
                .expect("a key")
                .0
                .into(),
            delay: None,
        });
        state = next;
    }
    TemporalCounterexample {
        initial_state: 0,
        prefix,
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: Some(Lasso {
            entry: 1,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        }),
        refinement: Some(RefinementFailure::AbstractUnfair {
            constraint: world
                .refinement()
                .facts()
                .abstract_operation_fairness()
                .next()
                .expect("one abstract fairness constraint")
                .clone(),
        }),
        blocked: Vec::new(),
        final_delay: None,
        closure_stutters: Vec::new(),
    }
}

/// FR-145-AC-4 (TC-550 step 4): a lasso whose loop returns to its entry
/// concrete state with other history values refuses
/// `invalid_runtime_input`/`invalid-value` and settles no result, and
/// replaying one lasso twice gives equal results.
#[trace("TC-550", "FR-145-AC-4")]
#[test]
fn a_loop_that_does_not_close_in_the_product_is_refused() {
    let unit = Unit::register();
    let world = unit.world(&register_history_ensured());
    let subject = aux(&world);
    let payload = drifting_lasso(&world);
    let Err(ReplayRefusal::ModelTrace(refusal)) = replay(&subject, &payload) else {
        panic!("the loop does not close");
    };
    assert_eq!(*refusal, ModelTraceRefusal::LoopDrifts { entry: 1 });
    assert_eq!(refusal.code(), fsl_replay::Code::InvalidRuntimeInput);
    assert_eq!(refusal.cause(), "invalid-value");

    let world = World::new(&divergence_refinement());
    let subject = cas(&world);
    let payload = lasso(outcome(&subject));
    assert_eq!(
        format!("{:?}", replay(&subject, &payload)),
        format!("{:?}", replay(&subject, &payload))
    );
}

/// FR-144-AC-2 (TC-549 step 2) and FR-144-AC-7 (TC-556 step 5):
/// `CasRefinesCounter` settles `proved`, `closed-scope`, `Uncertified`, its
/// safety half `Certified` and its liveness half `Uncertified`; without its
/// `ensure` row it settles `Certified`; its divergence variant settles
/// `refuted`, `decisive-counterexample`, after its lasso replays, with its
/// liveness half `Refuted`.
#[trace("TC-549", "FR-144-AC-2")]
#[trace("TC-556", "FR-144-AC-7")]
#[test]
fn a_proved_liveness_half_is_uncertified_and_a_replayed_lasso_refutes() {
    let world = World::new(&cas_refines_counter());
    let subject = cas(&world);
    let settled = settle_item(&subject, outcome(&subject));
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Uncertified,
        }
    ));
    assert_eq!(settled.record.label(), ResultLabel::Proved);
    assert_eq!(settled.record.basis(), SettlementBasis::ClosedScope);
    assert_eq!(settled.record.method(), "explicit-state");
    assert!(matches!(
        settled.safety(),
        Some(TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        })
    ));
    assert!(matches!(
        settled.liveness(),
        Some(TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Uncertified,
        })
    ));

    let safety_only = World::new(&mutated(
        &cas_refines_counter(),
        "ensure fair weak each Spec::Counter::inc;",
        "",
    ));
    let subject = cas(&safety_only);
    let settled = settle_item(&subject, outcome(&subject));
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        }
    ));
    assert!(matches!(
        settled.safety(),
        Some(TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        })
    ));
    assert!(settled.liveness().is_none());

    let world = World::new(&divergence_refinement());
    let subject = cas(&world);
    let settled = settle_item(&subject, outcome(&subject));
    assert!(matches!(settled.record.value(), TerminalValue::Refuted));
    assert_eq!(settled.record.label(), ResultLabel::Refuted);
    assert_eq!(
        settled.record.basis(),
        SettlementBasis::DecisiveCounterexample
    );
    assert!(settled.record.counterexample().is_some());
    assert!(matches!(
        settled.safety(),
        Some(TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        })
    ));
    assert!(matches!(settled.liveness(), Some(TerminalValue::Refuted)));
}

/// FR-630-AC-7/10 (TC-1590): the Box and nested Parcel initial snapshots hold
/// a reference from `a` to distinct object `b`, and the checked simulation
/// certificates accept the resulting abstract images.
#[trace("TC-1590", "FR-630-AC-7", "FR-630-AC-10")]
#[test]
fn composite_nested_reference_refinements_receive_checked_certificates() {
    for (name, field, variant) in [
        (
            "Box",
            "box",
            RingVariant {
                boxed_reference: true,
                composite_two_targets: true,
                ..RingVariant::default()
            },
        ),
        (
            "Parcel",
            "parcel",
            RingVariant {
                parcel_reference: true,
                composite_two_targets: true,
                ..RingVariant::default()
            },
        ),
    ] {
        let refinement = ring_is_queue(&format!("items = sequence[]; {field} = self.{field};"))
            .replace("Q::Queue::enq(self.ring, x)", "stutter")
            .replace("Q::Queue::deq(self.ring)", "stutter");
        let world = RingWorld::with(variant, &refinement);
        let subject = ring(&world);
        let checked = outcome(&subject);
        let settled = settle_item(&subject, checked);
        assert!(
            matches!(
                settled.record.value(),
                TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    certification: Certification::Certified,
                }
            ),
            "{name}: {:?}",
            settled.record
        );
        assert_eq!(settled.record.label(), ResultLabel::Proved, "{name}");
        assert!(
            matches!(
                settled.safety(),
                Some(TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    certification: Certification::Certified,
                })
            ),
            "{name}"
        );
    }
}

/// Run and settle a stuttering Ring-to-Queue refinement whose selected
/// composite field is copied from the corresponding concrete object.
fn assert_mapped_composite_refinement(
    variant: RingVariant,
    field: &str,
    verify: impl FnOnce(&ModelSystem<'_>, &ModelSystem<'_>),
) {
    let refinement = ring_is_queue(&format!("items = sequence[]; {field} = self.{field};"))
        .replace("Q::Queue::enq(self.ring, x)", "stutter")
        .replace("Q::Queue::deq(self.ring)", "stutter");
    let world = RingWorld::with(variant, &refinement);
    let subject = ring(&world);
    let checked = outcome(&subject);
    let settled = settle_item(&subject, checked);
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        }
    ));
    assert_eq!(settled.record.label(), ResultLabel::Proved);

    let root = TestRoot::new();
    let mut exec = root.exec();
    let systems = open_systems(
        &subject.refinement,
        &subject.concrete,
        subject.package,
        subject.abstract_initials.clone(),
        &mut exec,
    )
    .expect("the model systems open");
    verify(&systems.concrete, &systems.abstract_system);
}

/// FR-630-AC-8: a nominal tuple containing a reference and Boolean is read,
/// mapped to Queue, and certified with both literal values intact.
#[trace("FR-630-AC-8")]
#[test]
fn tuple_reference_refinement_settles_with_its_mapped_components() {
    assert_mapped_composite_refinement(
        RingVariant {
            tuple_reference: true,
            composite_two_targets: true,
            ..RingVariant::default()
        },
        "pair",
        |concrete, abstract_| {
            let composite_key = |system: &ModelSystem<'_>, package: &str, object: &str| {
                let fields = system.fields_of(&ring_key(package, object)).unwrap();
                let field = fields.iter().find(|field| field.name == "pair").unwrap();
                let ValueType::Composite(key) = field.value_type.as_ref() else {
                    panic!("Pair is composite")
                };
                key.clone()
            };
            let root = TestRoot::new();
            let exec = root.exec();
            let concrete_target = concrete
                .object_reference(&ring_key(RING, "Ring"), "b", &exec)
                .unwrap();
            let abstract_target = abstract_
                .object_reference(&ring_key(RING_QUEUE, "Queue"), "b", &exec)
                .unwrap();
            let filament_exact::Outcome::Completed(concrete_pair) =
                filament_exact::from_admitted_slots(
                    composite_key(concrete, RING, "Ring"),
                    vec![
                        FieldValue::Present(Value::Reference(concrete_target)),
                        FieldValue::Present(Value::Boolean(true)),
                    ]
                    .into_boxed_slice(),
                    fixture_bounds(),
                    fixture_storage(),
                )
            else {
                panic!("the concrete fixture tuple fits")
            };
            let filament_exact::Outcome::Completed(abstract_pair) =
                filament_exact::from_admitted_slots(
                    composite_key(abstract_, RING_QUEUE, "Queue"),
                    vec![
                        FieldValue::Present(Value::Reference(abstract_target)),
                        FieldValue::Present(Value::Boolean(true)),
                    ]
                    .into_boxed_slice(),
                    fixture_bounds(),
                    fixture_storage(),
                )
            else {
                panic!("the abstract fixture tuple fits")
            };
            for (system, package, population, field_key, expected) in [
                (concrete, RING, "rings", "Ring/pair", concrete_pair),
                (abstract_, RING_QUEUE, "queues", "Queue/pair", abstract_pair),
            ] {
                let state = system
                    .initial_states(&exec)
                    .expect("the fixture native initial domain constructs")[0]
                    .state();
                assert!(matches!(
                    filament_exact::planned_equality(
                        &state.populations[&ring_key(package, population)]["a"].fields
                            [&ring_key(package, field_key)],
                        &expected,
                        exec.bounds(),
                        exec.builder(),
                    ),
                    filament_exact::Outcome::Completed(true)
                ));
            }
        },
    );
}

/// FR-630-AC-9: a payload union keeps its active `Has` tag and mapped
/// reference when the analyzer certifies the refinement.
#[trace("FR-630-AC-9")]
#[test]
fn payload_union_refinement_settles_with_its_mapped_member() {
    assert_mapped_composite_refinement(
        RingVariant {
            union_reference: true,
            composite_two_targets: true,
            ..RingVariant::default()
        },
        "holder",
        |concrete, abstract_| {
            let composite_key = |system: &ModelSystem<'_>, package: &str, object: &str| {
                let fields = system.fields_of(&ring_key(package, object)).unwrap();
                let field = fields.iter().find(|field| field.name == "holder").unwrap();
                let ValueType::Composite(key) = field.value_type.as_ref() else {
                    panic!("Holder is composite")
                };
                key.clone()
            };
            let root = TestRoot::new();
            let exec = root.exec();
            let concrete_target = concrete
                .object_reference(&ring_key(RING, "Ring"), "b", &exec)
                .unwrap();
            let abstract_target = abstract_
                .object_reference(&ring_key(RING_QUEUE, "Queue"), "b", &exec)
                .unwrap();
            let filament_exact::Outcome::Completed(concrete_holder) =
                UnionValue::construct_admitted(
                    UnionMember::construct(
                        composite_key(concrete, RING, "Ring"),
                        "Has".to_owned(),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .expect("the Has case is declared"),
                    vec![Value::Reference(concrete_target)],
                    fixture_bounds(),
                    fixture_storage(),
                )
            else {
                panic!("the concrete fixture union fits")
            };
            let filament_exact::Outcome::Completed(abstract_holder) =
                UnionValue::construct_admitted(
                    UnionMember::construct(
                        composite_key(abstract_, RING_QUEUE, "Queue"),
                        "Has".to_owned(),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .expect("the Has case is declared"),
                    vec![Value::Reference(abstract_target)],
                    fixture_bounds(),
                    fixture_storage(),
                )
            else {
                panic!("the abstract fixture union fits")
            };
            for (system, package, population, field_key, expected) in [
                (concrete, RING, "rings", "Ring/holder", concrete_holder),
                (
                    abstract_,
                    RING_QUEUE,
                    "queues",
                    "Queue/holder",
                    abstract_holder,
                ),
            ] {
                let state = system
                    .initial_states(&exec)
                    .expect("the fixture native initial domain constructs")[0]
                    .state();
                assert!(matches!(
                    filament_exact::planned_equality(
                        &state.populations[&ring_key(package, population)]["a"].fields
                            [&ring_key(package, field_key)],
                        &expected,
                        exec.bounds(),
                        exec.builder(),
                    ),
                    filament_exact::Outcome::Completed(true)
                ));
            }
        },
    );
}

/// FR-899-AC-1/AC-5 (TC-2536/TC-550): a hidden-field peek loop refutes with
/// `HiddenUnfair`, and FR-145 reproduces it from the counterexample.
#[trace("TC-2536", "FR-899-AC-1", "FR-899-AC-5")]
#[test]
fn a_hidden_unfair_peek_lasso_replays_and_settles_refuted() {
    let unit = Unit::registers(&["r"], &["r"], AuxShape::Peeker);
    let refinement = hidden_register_history().replace(
        "step Impl::Register::write",
        "step Impl::Register::peek -> stutter;\nstep Impl::Register::write",
    );
    let world = unit.world(&refinement);
    let subject = aux(&world);
    let payload = lasso(outcome(&subject));
    assert!(matches!(
        payload.refinement.as_ref(),
        Some(RefinementFailure::HiddenUnfair { .. })
    ));
    let (failure, _) = reproduced(replay(&subject, &payload));
    assert_eq!(Some(failure), payload.refinement);
    let settled = settle_item(&subject, outcome(&subject));
    assert!(matches!(settled.record.value(), TerminalValue::Refuted));
    assert_eq!(settled.record.label(), ResultLabel::Refuted);
    assert_eq!(
        settled.record.basis(),
        SettlementBasis::DecisiveCounterexample
    );
    assert!(matches!(
        settled.safety(),
        Some(TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        })
    ));
    assert!(matches!(settled.liveness(), Some(TerminalValue::Refuted)));
}

/// FR-899-AC-7 (TC-2536/TC-550): `F_A = [fire1, fire2, fire3]` where `fire1`
/// and `fire2` are each satisfiable by some candidate cycle but not jointly,
/// and every candidate cycle violates `fire3`. The first constraint every
/// candidate cycle violates is `fire3`, not the joint prefix's `fire2`; replay
/// reproduces that name and does not reproduce another.
#[trace("TC-2536", "FR-899-AC-7")]
#[test]
fn the_first_constraint_every_candidate_cycle_violates_is_named_and_replays() {
    let contracts = "post Fire1Step using v on Spec::M::fire1 {\n\
          (pre(self.h) = 0 and self.h = 0 and self.v = pre(self.v)) or\n\
          (pre(self.h) != 0 and self.h = pre(self.h) and self.v = 1)\n\
        }\n\
        post Fire2Step using v on Spec::M::fire2 {\n\
          (pre(self.h) = 1 and self.h = 1 and self.v = pre(self.v)) or\n\
          (pre(self.h) != 1 and self.h = pre(self.h) and self.v = 1)\n\
        }\n\
        post Fire3Step using v on Spec::M::fire3 { self.v = 1 and self.h = pre(self.h) }\n";
    let unit = Unit::hidden_fairness_model(2, 0, &["fire1", "fire2", "fire3"], contracts)
        .with_hidden_initials(&[1]);
    let refinement = "refinement HiddenTick using inf abstract Spec concrete Impl {\n\
         population Spec::ms from Impl::ms;\n\
         object Spec::M from Impl::M { v = self.v; }\n\
         step Impl::M::tick -> any;\n\
         ensure fair weak Spec::M::fire1;\n\
         ensure fair weak Spec::M::fire2;\n\
         ensure fair weak Spec::M::fire3;\n}";
    let world = unit.world(refinement);
    let subject = aux(&world);
    let payload = lasso(outcome(&subject));
    let Some(RefinementFailure::HiddenUnfair { constraint }) = payload.refinement.as_ref() else {
        panic!("a hidden-unfair lasso: {:?}", payload.refinement);
    };
    assert_eq!(constraint.operation().name(), "fire3");
    let (failure, _) = reproduced(replay(&subject, &payload));
    assert_eq!(Some(failure), payload.refinement);

    let fire2 = world
        .refinement()
        .facts()
        .abstract_operation_fairness()
        .find(|constraint| constraint.operation().name() == "fire2")
        .cloned()
        .expect("the fire2 constraint");
    let mut renamed = payload.fixture_copy();
    renamed.refinement = Some(RefinementFailure::HiddenUnfair { constraint: fire2 });
    assert!(
        matches!(
            replay(&subject, &renamed),
            Ok(RefinementTraceSettlement::Inconclusive(_))
        ),
        "replay does not reproduce the joint-prefix name"
    );
}

/// FR-899-AC-7 (TC-2536): the same three constraints from the single initial
/// valuation `h = 0`. No candidate has `h = 1`, so `fire2` is unsatisfiable
/// alone as well, and the first constraint every candidate cycle violates is
/// `fire2`; the second initial valuation is what makes `fire3` the first.
#[trace("TC-2536", "FR-899-AC-7")]
#[test]
fn a_single_initial_valuation_names_fire2_as_the_first_violated_constraint() {
    let contracts = "post Fire1Step using v on Spec::M::fire1 {\n\
          (pre(self.h) = 0 and self.h = 0 and self.v = pre(self.v)) or\n\
          (pre(self.h) != 0 and self.h = pre(self.h) and self.v = 1)\n\
        }\n\
        post Fire2Step using v on Spec::M::fire2 {\n\
          (pre(self.h) = 1 and self.h = 1 and self.v = pre(self.v)) or\n\
          (pre(self.h) != 1 and self.h = pre(self.h) and self.v = 1)\n\
        }\n\
        post Fire3Step using v on Spec::M::fire3 { self.v = 1 and self.h = pre(self.h) }\n";
    let unit = Unit::hidden_fairness_model(2, 0, &["fire1", "fire2", "fire3"], contracts);
    let refinement = "refinement HiddenTick using inf abstract Spec concrete Impl {\n\
         population Spec::ms from Impl::ms;\n\
         object Spec::M from Impl::M { v = self.v; }\n\
         step Impl::M::tick -> any;\n\
         ensure fair weak Spec::M::fire1;\n\
         ensure fair weak Spec::M::fire2;\n\
         ensure fair weak Spec::M::fire3;\n}";
    let world = unit.world(refinement);
    let subject = aux(&world);
    let payload = lasso(outcome(&subject));
    let Some(RefinementFailure::HiddenUnfair { constraint }) = payload.refinement.as_ref() else {
        panic!("a hidden-unfair lasso: {:?}", payload.refinement);
    };
    assert_eq!(constraint.operation().name(), "fire2");
    let (failure, _) = reproduced(replay(&subject, &payload));
    assert_eq!(Some(failure), payload.refinement);
}

/// The steps of `operations`, each the first successor of the state before
/// it whose transition is of that operation's text.
fn walk(system: &ModelSystem<'_>, operations: &[String]) -> Vec<ModelStep<ConcreteTransition>> {
    let root = TestRoot::new();
    let mut exec = root.exec();
    let mut state = system
        .initial_states(&exec)
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let mut steps = Vec::new();
    for operation in operations {
        let (transition, next) = system
            .successors(&state, &mut exec)
            .expect("the state expands")
            .successors
            .into_iter()
            .find(|(transition, _)| transition.operation() == operation)
            .unwrap_or_else(|| panic!("{operation} is enabled"));
        steps.push(ModelStep {
            transition: ConcreteTransition::Model(transition),
            post_state: system
                .state_key(
                    &next,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &exec,
                )
                .expect("a key")
                .0
                .into(),
            delay: None,
        });
        state = next;
    }
    steps
}

/// A lasso over `steps` that re-enters at `entry`, recording `failure`.
fn handmade(
    steps: Vec<ModelStep<ConcreteTransition>>,
    entry: usize,
    terminal_stutter: bool,
    failure: RefinementFailure,
) -> TemporalCounterexample<ConcreteTransition> {
    TemporalCounterexample {
        initial_state: 0,
        prefix: steps,
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: Some(Lasso {
            entry,
            terminal_stutter,
            terminal_stutter_delay: None,
        }),
        refinement: Some(failure),
        blocked: Vec::new(),
        final_delay: None,
        closure_stutters: Vec::new(),
    }
}

fn pair_operations(unit: &Unit, names: &[&str]) -> Vec<String> {
    names
        .iter()
        .map(|name| {
            operation_identity_text(&unit.concrete_key(&format!("Pair/{name}"))).expect("a text")
        })
        .collect()
}

/// Replay of the lasso `loop_of` over `unit`'s refinement `rows`, recorded
/// as `failure` for the `F_A` constraint at `constraint`.
fn replay_probe(
    unit: &Unit,
    rows: &[&str],
    loop_of: &[&str],
    constraint: usize,
    failure: fn(filament_semantic_value::fairness::FairnessConstraint) -> RefinementFailure,
) -> Result<RefinementTraceSettlement, ReplayRefusal> {
    let world = unit.world(&probe_refinement(rows));
    let subject = aux(&world);
    let system = world.concrete_system(&mut crate::route::TestRoot::new().exec());
    let steps = walk(&system, &pair_operations(unit, loop_of));
    let constraint = world
        .refinement()
        .facts()
        .abstract_operation_fairness()
        .nth(constraint)
        .expect("the selected abstract fairness constraint")
        .clone();
    replay(&subject, &handmade(steps, 0, false, failure(constraint)))
}

fn unfair(constraint: filament_semantic_value::fairness::FairnessConstraint) -> RefinementFailure {
    RefinementFailure::AbstractUnfair { constraint }
}

fn divergence(
    constraint: filament_semantic_value::fairness::FairnessConstraint,
) -> RefinementFailure {
    RefinementFailure::Divergence {
        constraint: Some(constraint),
        protocol_class: None,
    }
}

fn assert_lasso_pair(
    settlement: Result<RefinementTraceSettlement, ReplayRefusal>,
    claimed: RefinementFailure,
    actual: RefinementFailure,
) {
    let RefinementTraceSettlement::Inconclusive(fsl_replay::DisagreementCause::Failure {
        expected,
        recomputed,
    }) = settlement.expect("the lasso replays")
    else {
        panic!("replay must retain both failures");
    };
    assert_eq!(expected.failure, claimed);
    assert_eq!(recomputed.failure, actual);
    assert!(expected.evaluation.is_none() && recomputed.evaluation.is_none());
}

fn agrees(settlement: Result<RefinementTraceSettlement, ReplayRefusal>) -> bool {
    match settlement.expect("the lasso replays") {
        RefinementTraceSettlement::Reproduced { .. } => true,
        RefinementTraceSettlement::Inconclusive(_) => false,
        other @ RefinementTraceSettlement::Stopped(_) => panic!("{other:?}"),
    }
}

const FLIP_B: &str = "ensure fair weak whole Spec::Pair::flipB;";
const FLIP_A: &str = "ensure fair weak whole Spec::Pair::flipA;";

#[trace("FR-145-AC-10", "FR-145-AC-11")]
#[test]
fn an_undeclared_recorded_constraint_does_not_hide_the_actual_violation() {
    let unit = Unit::probe_pair(
        probe_contracts(["", "", NEVER, NEVER], ["", "", ""]),
        &[(0, 0)],
    );
    let world_a = unit.world(&probe_refinement(&[FLIP_A]));
    let world = unit.world(&probe_refinement(&[FLIP_B]));
    let claimed = unfair(
        world_a
            .refinement()
            .facts()
            .abstract_operation_fairness()
            .next()
            .expect("flipA")
            .clone(),
    );
    let actual = unfair(
        world
            .refinement()
            .facts()
            .abstract_operation_fairness()
            .next()
            .expect("flipB")
            .clone(),
    );
    let subject = aux(&world);
    let system = world.concrete_system(&mut crate::route::TestRoot::new().exec());
    let replay_cycle = |operation: &str| {
        let steps = walk(&system, &pair_operations(&unit, &[operation, operation]));
        replay(&subject, &handmade(steps, 0, false, claimed.clone()))
    };
    assert_lasso_pair(replay_cycle("flipA"), claimed.clone(), actual);
    assert!(matches!(replay_cycle("flipB"),
        Ok(RefinementTraceSettlement::Inconclusive(fsl_replay::DisagreementCause::Verdicts {replayed, ..}))
        if replayed.category() == filament_semantic_value::catalog::Category::Success));
}

/// FR-145-AC-3 (TC-550 step 3): replay reproduces a lasso only when the
/// recorded constraint is enabled at the mapped state of every loop state
/// and taken by no loop step. A loop that leaves it disabled at one state,
/// a loop that takes it, and a lasso that records another constraint than the
/// one the loop violates are each `inconclusive`.
#[trace("TC-550", "FR-145-AC-3")]
#[test]
fn a_loop_reproduces_only_when_the_recorded_constraint_is_owed_and_never_taken() {
    // flipB is enabled abstractly at `a = 0` only, and the loop flips `a`.
    let disabled = Unit::probe_pair(
        probe_contracts(["", NEVER, NEVER, NEVER], ["", "self.a = 0", ""]),
        &[(0, 0)],
    );
    assert!(!agrees(replay_probe(
        &disabled,
        &[FLIP_B],
        &["flipA", "flipA"],
        0,
        unfair
    )));

    // The loop `flipB, flipB` takes flipB at every step.
    let taken = Unit::probe_pair(
        probe_contracts(["", "", NEVER, NEVER], ["", "", ""]),
        &[(0, 0)],
    );
    assert!(!agrees(replay_probe(
        &taken,
        &[FLIP_B],
        &["flipB", "flipB"],
        0,
        unfair
    )));

    // The loop `flipA, flipA` takes flipA and not flipB.
    let flipping = Unit::probe_pair(
        probe_contracts(["", "", NEVER, NEVER], ["", "", ""]),
        &[(0, 0)],
    );
    let rows = [FLIP_A, FLIP_B];
    assert!(!agrees(replay_probe(
        &flipping,
        &rows,
        &["flipA", "flipA"],
        0,
        unfair
    )));
    assert!(agrees(replay_probe(
        &flipping,
        &rows,
        &["flipA", "flipA"],
        1,
        unfair
    )));
}

/// FR-145-AC-3 (TC-550 step 3): a loop is `Divergence` when every step is a
/// `stutter` and `AbstractUnfair` as soon as one takes an abstract step.
#[trace("TC-550", "FR-145-AC-3")]
#[test]
fn a_loop_is_a_divergence_only_when_every_step_stutters() {
    let unit = Unit::probe_pair(
        probe_contracts(["", NEVER, NEVER, ""], ["", "", ""]),
        &[(0, 0)],
    );
    let rows = [FLIP_B];
    let mixed = ["peek", "flipA", "flipA"];
    assert!(agrees(replay_probe(&unit, &rows, &mixed, 0, unfair)));
    assert!(!agrees(replay_probe(&unit, &rows, &mixed, 0, divergence)));
    let stuttering = ["peek"];
    assert!(agrees(replay_probe(
        &unit,
        &rows,
        &stuttering,
        0,
        divergence
    )));
    assert!(!agrees(replay_probe(&unit, &rows, &stuttering, 0, unfair)));
}

/// FR-145-AC-3 (TC-550 step 3): the terminal stutter is a step of the loop
/// that takes no class. At `value` 2 of `Halting` the abstract `inc` is
/// disabled, so a terminal-stutter lasso recorded there is `inconclusive`
/// as `Divergence` and as `AbstractUnfair`; at `value` 1 it is enabled.
#[trace("TC-550", "FR-145-AC-3", "FR-145-AC-11")]
#[test]
fn a_terminal_stutter_loop_is_read_at_its_mapped_state() {
    let replay_halt = |limit: u32, incs: usize, failure: fn(_) -> RefinementFailure| {
        let unit = Unit::halting(limit, "");
        let world = unit.world(&halting_refinement(true));
        let subject = aux(&world);
        let system = world.concrete_system(&mut crate::route::TestRoot::new().exec());
        let inc = operation_identity_text(&unit.concrete_key("Counter/inc")).expect("a text");
        let steps = walk(&system, &vec![inc; incs]);
        let constraint = world
            .refinement()
            .facts()
            .abstract_operation_fairness()
            .next()
            .expect("one abstract fairness constraint")
            .clone();
        replay(&subject, &handmade(steps, incs, true, failure(constraint)))
    };
    assert!(!agrees(replay_halt(2, 2, divergence)));
    assert!(!agrees(replay_halt(2, 2, unfair)));
    let actual = reproduced(replay_halt(1, 1, divergence)).0;
    let RefinementFailure::Divergence {
        constraint: Some(constraint),
        protocol_class: None,
    } = &actual
    else {
        panic!("the terminal stutter violates inc");
    };
    assert_lasso_pair(
        replay_halt(1, 1, unfair),
        unfair(constraint.clone()),
        actual,
    );
}

/// FR-145 "Lasso" (TC-550): the loop must close in the concrete model. The
/// loop `beginA` leaves the compare-and-set counter in a state with the same
/// mapped value and history but another concrete state, which refuses
/// `LoopOpen` whatever the product says.
#[trace("TC-550", "FR-145-AC-4")]
#[test]
fn a_loop_open_in_the_concrete_model_is_refused() {
    let world = World::new(&cas_refines_counter());
    let subject = cas(&world);
    let system = world.concrete_system(&mut crate::route::TestRoot::new().exec());
    let begin = operation_identity_text(&key(CAS, "Counter/beginA")).expect("a text");
    let steps = walk(&system, &[begin]);
    let constraint = world
        .refinement()
        .facts()
        .abstract_operation_fairness()
        .next()
        .expect("one abstract fairness constraint")
        .clone();
    let payload = handmade(steps, 0, false, divergence(constraint));
    let Err(ReplayRefusal::ModelTrace(refusal)) = replay(&subject, &payload) else {
        panic!("the loop does not close");
    };
    assert_eq!(*refusal, ModelTraceRefusal::LoopOpen { entry: 0, steps: 1 });
}

/// FR-899-AC-5 (TC-2537): replay reproduces a strong-fairness lasso when the
/// abstract class is enabled at some loop state and no loop edge takes it.
#[trace("TC-2537", "FR-899-AC-5", "FR-145-AC-11")]
#[test]
fn a_lasso_of_a_strong_constraint_replays_when_enabled_at_some_loop_state() {
    let unit = Unit::probe_pair(
        probe_contracts(["", NEVER, NEVER, ""], ["", "", ""]),
        &[(0, 0)],
    );
    let strong = "ensure fair strong whole Spec::Pair::flipB;";
    let actual = reproduced(replay_probe(&unit, &[strong], &["peek"], 0, divergence)).0;
    let RefinementFailure::Divergence {
        constraint: Some(constraint),
        protocol_class: None,
    } = &actual
    else {
        panic!("a strong constraint on a stuttering loop is divergence");
    };
    assert_lasso_pair(
        replay_probe(&unit, &[strong], &["peek"], 0, unfair),
        unfair(constraint.clone()),
        actual,
    );

    let taking = Unit::probe_pair(
        probe_contracts(["", "", NEVER, ""], ["", "", ""]),
        &[(0, 0)],
    );
    assert!(!agrees(replay_probe(
        &taking,
        &[strong],
        &["flipB", "flipB"],
        0,
        unfair
    )));
}

/// FR-899-AC-5 (TC-2537): the strong abstract-fairness lasso reproduces, but
/// a loop that takes the constrained abstract transition does not.
#[trace("TC-2537", "FR-899-AC-5", "FR-145-AC-11")]
#[test]
fn strong_abstract_unfairness_replays_and_rejects_a_fair_loop() {
    let unit = Unit::probe_pair(
        probe_contracts(["", "self.a = 0", "", ""], ["", "self.a = 0", ""]),
        &[(0, 0)],
    );
    let rows = [
        "assume fair weak each Impl::Pair::flipA;",
        "ensure fair strong whole Spec::Pair::flipB;",
    ];
    let world = unit.world(&probe_refinement(&rows));
    let subject = aux(&world);
    let checked = outcome(&subject);
    let payload = match checked.liveness {
        Some(LivenessHalf::Checked(ModelCheckOutcome::Violated { counterexample, .. })) => {
            *counterexample
        }
        other => panic!("strong fairness refutation: {other:?}"),
    };
    assert!(matches!(
        payload.refinement.as_ref(),
        Some(RefinementFailure::AbstractUnfair { .. })
    ));
    let actual = reproduced(replay(&subject, &payload)).0;
    let RefinementFailure::AbstractUnfair { constraint } = &actual else {
        panic!("the taking loop violates flipB");
    };
    let mut switched = payload.fixture_copy();
    let claimed = divergence(constraint.clone());
    switched.refinement = Some(claimed.clone());
    assert_lasso_pair(replay(&subject, &switched), claimed, actual);

    let system = world.concrete_system(&mut crate::route::TestRoot::new().exec());
    let steps = walk(
        &system,
        &pair_operations(&unit, &["flipB", "flipB", "flipA", "flipA"]),
    );
    let constraint = world
        .refinement()
        .facts()
        .abstract_operation_fairness()
        .next()
        .expect("the strong abstract fairness constraint")
        .clone();
    let edited = handmade(
        steps,
        0,
        false,
        RefinementFailure::AbstractUnfair { constraint },
    );
    assert!(!agrees(replay(&subject, &edited)));
}

/// FR-144 Settlement (TC-549): a liveness half that a limit stops settles
/// `Incomplete` naming the limit, never `failed`, and one that cannot decide
/// settles `inconclusive` with `UndecidedSuccessor`.
#[trace("TC-549")]
#[test]
fn a_stopped_or_undecided_liveness_half_settles_by_its_cause() {
    let world = World::new(&cas_refines_counter());
    let subject = cas(&world);
    let with = |half| RefinementOutcome {
        safety: outcome(&subject).safety,
        liveness: Some(LivenessHalf::Checked(half)),
    };
    let reached = ModelCheckLimit::MaxTransitions.stop_record(7, None);
    let settled = settle_item(
        &subject,
        with(ModelCheckOutcome::Stopped {
            stop: reached.clone(),
            stats: RunStats::default(),
        }),
    );
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxTransitions.setting()) && stop.bound == Some(7)
    ));
    assert_eq!(settled.record.label(), ResultLabel::Failed);
    assert_eq!(settled.record.execution(), Execution::ResourceIncomplete);
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if **stop == reached
    ));
    assert!(matches!(
        (settled.liveness(), settled.record.value()),
        (
            Some(TerminalValue::Incomplete(IncompleteCause::Stopped { stop: liveness_stop })),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop: record_stop })
        )
            if liveness_stop.setting == Some(ModelCheckLimit::MaxTransitions.setting())
                && record_stop.setting == Some(ModelCheckLimit::MaxTransitions.setting())
    ));

    let settled = settle_item(
        &subject,
        with(ModelCheckOutcome::Undecided {
            cause: UndecidedCause::UndecidedSuccessor,
            stats: RunStats::default(),
        }),
    );
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor)
    ));
    assert!(matches!(
        settled.safety(),
        Some(TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        })
    ));
}

/// FR-144 Settlement (TC-549): the item's value is the safety half's unless
/// that is proved, even when the refinement's liveness half is
/// `Unsupported`; the half is still recorded beside it.
#[trace("TC-549")]
#[test]
fn an_unsupported_liveness_half_does_not_replace_a_safety_half_that_is_not_proved() {
    let world = World::new(&cas_refines_counter());
    let subject = cas(&world);
    let settled = settle_item(
        &subject,
        RefinementOutcome {
            safety: SafetyOutcome::Undecided {
                cause: SafetyUndecided::NoInitialState,
                stats: RunStats::default(),
            },
            liveness: Some(LivenessHalf::Unsupported(UnavailabilityCause::SolverAbsent)),
        },
    );
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
    ));
    assert!(matches!(
        (settled.safety(), settled.record.value()),
        (
            Some(TerminalValue::Inconclusive(
                InconclusiveCause::NoInitialState
            )),
            TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
        )
    ));
    assert!(matches!(
        settled.liveness(),
        Some(TerminalValue::Unsupported(
            UnavailabilityCause::SolverAbsent
        ))
    ));
}

/// FR-144 Settlement (TC-549): a refusal `check_refinement` returned for a
/// second-phase fault settles the item `failed` with that fault and no half
/// value. The fault is the one `abstract_classes` returns for a system that
/// does not declare `F_A`'s operation; that `check_refinement` returns such a
/// fault as a refusal is covered by the unit test in `refine.rs`.
#[trace("TC-549")]
#[test]
fn a_second_phase_fault_settles_the_item_failed_with_no_half_value() {
    let world = World::new(&cas_refines_counter());
    let swapped = world.concrete_system(&mut crate::route::TestRoot::new().exec());
    let abstract_fairness: Vec<_> = world
        .refinement()
        .facts()
        .abstract_operation_fairness()
        .cloned()
        .collect();
    let Err(fault) = abstract_classes(&swapped, &abstract_fairness, &[]) else {
        panic!("the swapped system declares no operation of F_A");
    };
    assert_eq!(
        fault,
        InternalFault::new(
            "refinement-liveness",
            "an-abstract-fairness-names-a-declared-operation"
        )
    );

    let settled = settle_refinement_refusal(&fault, &ModelCheckLimits::default());
    assert!(matches!(settled.record.value(), TerminalValue::Failed));
    assert_eq!(settled.record.label(), ResultLabel::Failed);
    assert_eq!(settled.record.execution(), Execution::Failed);
    assert!(settled.safety().is_none());
    assert!(settled.liveness().is_none());
    assert_eq!(settled.fault, Some(fault));
}

const UE6_FUNCTION: &str = "function q using v(x: Integer): Integer pure { 6 mod x }\n";

/// The counter pair under `contracts`, checked in `Kernel` mode.
fn ue6_world(contracts: &str) -> World {
    World::with_mode(
        Variant::CAS,
        &format!("{UE6_FUNCTION}{contracts}{}", cas_refines_counter()),
        CheckMode::Kernel,
    )
}

/// ADR-018 UE-6, ADR-020 RE-5: an undefined contract conjunction of either
/// model refutes the refinement, the replay reproduces the failure
/// `UndefinedContract` with the clause (the concrete model's state conjunction
/// and the abstract model's guard are the two replay arms), and the item
/// settles `refuted`.
#[trace("TC-554", "FR-142-AC-9")]
#[test]
fn an_undefined_contract_replays_and_settles_refuted() {
    for (contracts, clause) in [
        (
            "pre PeekPre using v on Impl::Counter::peek { q(2 - self.value) >= 0 }\n\
             post PeekPost using v on Impl::Counter::peek { self.value = pre(self.value) }\n",
            "PeekPre",
        ),
        (
            "pre AbsGuard using v on Spec::Counter::inc { q(1 - self.value) >= 0 }\n\
             post AbsPost using v on Spec::Counter::inc { true }\n",
            "AbsGuard",
        ),
    ] {
        let world = ue6_world(contracts);
        let subject = cas(&world);
        let outcome = check(&subject);
        let payload = counterexample_ref(&outcome);
        let Some(RefinementFailure::UndefinedContract {
            clause: named,
            position,
        }) = payload.refinement.clone()
        else {
            panic!("{clause}: an undefined contract: {:?}", payload.refinement);
        };
        assert_eq!(named, clause);
        let settlement = replay(&subject, payload).expect("replays");
        assert!(
            matches!(
                &settlement,
                RefinementTraceSettlement::Reproduced {
                    failure: RefinementFailure::UndefinedContract { position: at, clause: also },
                    ..
                } if *at == position && also == clause
            ),
            "{clause}: {settlement:?}"
        );
        let record = settle(&subject, outcome);
        assert!(
            matches!(record.value(), TerminalValue::Refuted),
            "{clause}: {record:?}"
        );
        assert_eq!(record.basis(), SettlementBasis::DecisiveCounterexample);
    }
}

/// ADR-018 UE-6, ADR-020 RE-5: a step row `any` expands the abstract
/// candidates itself (`decide_step`), and an abstract guard with no value at
/// a candidate refutes there. The failure replays and the item settles
/// `refuted`.
#[trace("TC-554", "FR-142-AC-9")]
#[test]
fn an_undefined_abstract_guard_under_an_any_row_replays_and_settles_refuted() {
    let contracts = "pre AbsGuard using v on Spec::Counter::inc { q(1 - self.value) >= 0 }\n\
                     post AbsPost using v on Spec::Counter::inc { true }\n";
    let refinement = mutated(
        &cas_refines_counter(),
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitA -> any;",
    );
    let world = World::with_mode(
        Variant::CAS,
        &format!("{UE6_FUNCTION}{contracts}{refinement}"),
        CheckMode::Kernel,
    );
    let subject = cas(&world);
    let outcome = check(&subject);
    let payload = counterexample_ref(&outcome);
    let Some(RefinementFailure::UndefinedContract { clause, position }) =
        payload.refinement.clone()
    else {
        panic!("an undefined contract: {:?}", payload.refinement);
    };
    assert_eq!(clause, "AbsGuard");
    let settlement = replay(&subject, payload).expect("replays");
    assert!(
        matches!(
            &settlement,
            RefinementTraceSettlement::Reproduced {
                failure: RefinementFailure::UndefinedContract { position: at, .. },
                ..
            } if *at == position
        ),
        "{settlement:?}"
    );
    assert!(matches!(
        settle(&subject, outcome).value(),
        TerminalValue::Refuted
    ));
}
