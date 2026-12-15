// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-3534 refinement probes: a reachable `step` guard with no value is
//! refuted as an undefined evaluation (ADR-020 RE-5, ADR-018 UE-6), and a
//! refused one leaves the refinement undecided (FR-142-AC-9).

use filament_exact::Cancel;
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::model_check::{check_refinement, RefinementCheckRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_replay::{
    replay_refinement_trace, settle_refinement_safety, CounterexampleKind, ModelCheckLimits,
    RefinementFailure, RefinementRead, SafetyOutcome, SafetyUndecided, SettlementBasis,
    SimulationCertificateRequest, TerminalValue, Undetermined,
};
use ix_trace_rs::trace;

use crate::refinement_fixture::{cas_refines_counter, Variant, World, UNLIMITED};

/// The position both refuted fixtures report: position 4 of the counter pair's
/// refinement run, where each guard first has no value.
const POSITION_PEEK: u64 = 4;
const POSITION_ABSTRACT: u64 = 4;

const Q: &str = "function q using v(x: Integer): Integer pure { 6 mod x }\n";
/// Refused, not undefined, for an argument outside `0..=1`: `CheckMode::Kernel`
/// leaves the conversion to the evaluation.
const R: &str = "function r using v(x: Integer): Int[0, 1] pure { convert<Int[0, 1]>(x) }\n";

/// The counter pair under the function `prelude` declares and `contracts`,
/// checked in `Kernel` mode.
fn world_with(prelude: &str, contracts: &str) -> World {
    World::with_mode(
        Variant::CAS,
        &format!("{prelude}{contracts}{}", cas_refines_counter()),
        CheckMode::Kernel,
    )
}

fn outcome_in(world: &World) -> SafetyOutcome {
    check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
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
    .expect("the refinement is checked")
    .safety
}

/// The undefined contract the refinement is refuted with: the failure's
/// position and clause, after the counterexample's kind is checked.
fn refuted_with(contracts: &str) -> (u64, String) {
    let outcome = outcome_in(&world_with(Q, contracts));
    let SafetyOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("expected a refutation (RE-5): {outcome:?}");
    };
    assert!(
        matches!(
            counterexample.kind,
            CounterexampleKind::UndefinedEvaluation(_)
        ),
        "an undefined evaluation: {:?}",
        counterexample.kind
    );
    let Some(RefinementFailure::UndefinedContract { position, clause }) =
        counterexample.refinement.clone()
    else {
        panic!(
            "the failure is an undefined contract: {:?}",
            counterexample.refinement
        );
    };
    (position, clause)
}

#[trace("TC-554", "FR-142-AC-9")]
#[test]
fn ue6_refinement_concrete_stutter_guard() {
    let (position, clause) = refuted_with(
        "pre PeekPre using v on Impl::Counter::peek { q(2 - self.value) >= 0 }\n\
         post PeekPost using v on Impl::Counter::peek { self.value = pre(self.value) }\n",
    );
    assert_eq!((position, clause.as_str()), (POSITION_PEEK, "PeekPre"));
}

#[trace("TC-554", "FR-142-AC-9")]
#[test]
fn ue6_refinement_abstract_guard() {
    let (position, clause) = refuted_with(
        "pre AbsGuard using v on Spec::Counter::inc { q(1 - self.value) >= 0 }\n\
         post AbsPost using v on Spec::Counter::inc { true }\n",
    );
    assert_eq!((position, clause.as_str()), (POSITION_ABSTRACT, "AbsGuard"));
}

/// The refinement's safety outcome is the undecided successor a refused
/// conjunction leaves.
fn assert_refused_is_undecided(contracts: &str) {
    let outcome = outcome_in(&world_with(R, contracts));
    assert!(
        matches!(
            outcome,
            SafetyOutcome::Undecided {
                cause: SafetyUndecided::Undetermined(Undetermined::UndecidedSuccessor),
                ..
            }
        ),
        "a refused conjunction is an undecided successor: {outcome:?}"
    );
}

/// FR-142-AC-9: `peek`'s precondition is refused at the reachable concrete
/// state `value = 2` (`convert<Int[0, 1]>(2)`).
#[trace("TC-554", "FR-142-AC-9")]
#[test]
fn ue6_refinement_refused_concrete_stutter_guard_is_undecided() {
    assert_refused_is_undecided(
        "pre PeekPre using v on Impl::Counter::peek { r(self.value) >= 0 }\n\
         post PeekPost using v on Impl::Counter::peek { self.value = pre(self.value) }\n",
    );
}

/// FR-142-AC-9: the abstract `inc`'s precondition is refused at the mapped
/// state `value = 1` (`convert<Int[0, 1]>(2)`).
#[trace("TC-554", "FR-142-AC-9")]
#[test]
fn ue6_refinement_refused_abstract_guard_is_undecided() {
    assert_refused_is_undecided(
        "pre AbsGuard using v on Spec::Counter::inc { r(2 * self.value) >= 0 }\n\
         post AbsPost using v on Spec::Counter::inc { true }\n",
    );
}

/// FR-144-AC-6: the reachable concrete contract guard `PeekPre` with no value
/// settles the item `refuted`, `decisive-counterexample`, and only because
/// FR-145's replay reproduces the undefined contract at the same position and
/// clause (ADR-018 UE-6, ADR-020 RE-5).
#[trace("TC-555", "FR-144-AC-6")]
#[test]
fn ue6_refinement_concrete_guard_settles_refuted_after_replay() {
    let contracts = "pre PeekPre using v on Impl::Counter::peek { q(2 - self.value) >= 0 }\n\
         post PeekPost using v on Impl::Counter::peek { self.value = pre(self.value) }\n";
    let world = world_with(Q, contracts);
    let outcome = outcome_in(&world);
    let concrete = world.concrete_request(UNLIMITED);
    let initials = vec![world.abstract_initial()];
    let replays = std::cell::Cell::new(0_u32);
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 1_000_000,
        },
    );
    let record = settle_refinement_safety(
        outcome,
        &ModelCheckLimits::default(),
        &SimulationCertificateRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            concrete: fsl_analyze::analyze::checked_subject(&concrete, Vec::new())
                .expect("the concrete input names its package"),
            refinement: RefinementRead::name(&world.refinement()).to_owned(),
            abstract_initial: initials.clone().into(),
        },
        &mut output_owner,
        &filament_exact::Cancel::new(),
        |payload| {
            replays.set(replays.get() + 1);
            let settled = replay_refinement_trace(
                &fsl_replay::RefinementReplayRequest {
                    cancel: &filament_exact::Cancel::new(),
                    subject: SimulationCertificateRequest {
                        concrete_protocol_binding: None,
                        abstract_protocol_binding: None,
                        concrete: fsl_analyze::analyze::checked_subject(&concrete, Vec::new())
                            .expect("the native concrete subject"),
                        refinement: RefinementRead::name(&world.refinement()).to_owned(),
                        abstract_initial: initials.clone().into(),
                    },
                    limits: ModelCheckLimits::default(),
                    retained: None,
                },
                payload,
            );
            if let Ok(fsl_replay::RefinementTraceSettlement::Reproduced { failure, .. }) = &settled
            {
                assert_eq!(
                    failure,
                    &RefinementFailure::UndefinedContract {
                        position: POSITION_PEEK,
                        clause: "PeekPre".to_owned(),
                    }
                );
            }
            settled
        },
    )
    .expect("the fixture native construction succeeds");
    assert_eq!(replays.get(), 1, "the settlement consults the replay once");
    assert!(matches!(&record.value, TerminalValue::Refuted));
    assert_eq!(record.basis, SettlementBasis::DecisiveCounterexample);
    let kind = record.counterexample.map(|payload| payload.kind);
    assert!(
        matches!(kind, Some(CounterexampleKind::UndefinedEvaluation(_))),
        "cause UndefinedEvaluation: {kind:?}"
    );
}
