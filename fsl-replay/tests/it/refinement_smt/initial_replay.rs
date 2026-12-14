// SPDX-License-Identifier: AGPL-3.0-or-later
//! Initial-query request contracts through the fixed public settlement API.

use super::*;
use crate::refinement_fixture::UNLIMITED;
use fsl_replay::{
    CounterexampleKind, InitialRefinementReplay, RefinementFailure, TemporalCounterexample,
};

fn initial_failure(world: &World) -> TemporalCounterexample {
    let concrete = world.concrete_system(UNLIMITED);
    let abstract_ = world.abstract_system(UNLIMITED);
    let states = concrete
        .initial_states()
        .expect("the selected concrete initial domain");
    let fsl_replay::StepVerdict::Fails(failure) = fsl_replay::refinement::check_initial(
        &world.refinement(),
        &concrete,
        &abstract_,
        0,
        states[0].state(),
    ) else {
        panic!("value one does not map to the selected abstract value zero");
    };
    assert_eq!(
        *failure,
        RefinementFailure::InitialNotAbstract { initial: 0 }
    );
    TemporalCounterexample {
        initial_state: 0,
        prefix: Vec::new(),
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: None,
        blocked: Vec::new(),
        refinement: Some(*failure),
        final_delay: None,
        closure_stutters: Vec::new(),
    }
}

fn candidate(payload: &TemporalCounterexample) -> InitialRefinementReplay<'_> {
    InitialRefinementReplay {
        record: 0,
        query: QueryPart::Base,
        initial: payload.initial_state,
        payload,
    }
}

fn settle(
    selected: &fsl_replay::RefinementSmtRequest<'_>,
    cancel: &Cancel,
    evidence: Option<InitialRefinementReplay<'_>>,
    owner: OutputAdmission,
) -> StepRecordsSettlement {
    let certification = certify_step_records(
        selected,
        None,
        7,
        &CertificateCheckLimits::default(),
        cancel,
        owner,
    )
    .expect("the original request supplies the Initial query selection");
    let mut verdicts = holding_verdicts(8);
    verdicts[0] = StepRecordVerdict::Counterexample;
    settle_step_records(verdicts, certification, &[], evidence)
        .expect("the native Initial request has no physical construction failure")
}

fn world() -> World {
    World::with(
        Variant {
            concrete_value: 1,
            ..Variant::CAS
        },
        &cas_refines_counter(),
    )
}

#[trace("FR-1051-AC-42", "FR-1051-AC-43", "FR-1051-AC-44", "FR-146-AC-8")]
#[test]
fn the_bound_initial_query_reproduces_its_own_native_initial_failure() {
    let world = world();
    let payload = initial_failure(&world);
    with_request(&world, |request| {
        let selected = smt_request(request);
        let cancel = Cancel::new();
        let checked = fsl_replay_certificate_check::model_check::refinement_replay::replay_initial_refinement_query(
            &selected, payload.initial_state, &payload, &cancel,
        );
        assert!(
            matches!(
                &checked,
                Ok(fsl_replay::RefinementTraceSettlement::Reproduced { .. })
            ),
            "{checked:?}"
        );
        let mut owner = output_owner();
        owner.admit_work(3).unwrap();
        owner.admit_output_materialization(17).unwrap();
        let original_limit = owner.output_limit();
        let settled = settle(&selected, &cancel, Some(candidate(&payload)), owner);
        assert!(
            matches!(
                settled.safety().value.native_value(),
                TerminalValue::Refuted
            ),
            "{settled:?}"
        );
        assert_eq!(
            settled.safety().basis,
            SettlementBasis::DecisiveCounterexample
        );
        assert_eq!(settled.output_owner.output_limit(), original_limit);
        assert_eq!(
            (
                settled.output_owner.work_units(),
                settled.output_owner.output_bytes()
            ),
            (3, 17)
        );
    });
}

#[trace("FR-1051-AC-43", "FR-1051-AC-44", "FR-146-AC-8")]
#[test]
fn an_initial_query_rejects_other_records_parts_indices_and_trace_shapes() {
    let world = world();
    let payload = initial_failure(&world);
    with_request(&world, |request| {
        let selected = smt_request(request);
        let cancel = Cancel::new();
        for wrong in 0..5 {
            let mut evidence = candidate(&payload);
            match wrong {
                0 => evidence.record = 1,
                1 => evidence.query = QueryPart::Step { row: Some(0) },
                2 => evidence.initial = 1,
                3 => evidence.query = QueryPart::Step { row: None },
                4 => {
                    let settled = settle(&selected, &cancel, None, output_owner());
                    assert!(!matches!(
                        settled.safety().value.native_value(),
                        TerminalValue::Refuted
                    ));
                    continue;
                }
                _ => unreachable!(),
            }
            let settled = settle(&selected, &cancel, Some(evidence), output_owner());
            assert!(
                !matches!(
                    settled.safety().value.native_value(),
                    TerminalValue::Refuted
                ),
                "case {wrong}"
            );
        }
        let mut mismatched_index = payload.clone();
        mismatched_index.refinement = Some(RefinementFailure::InitialNotAbstract { initial: 1 });
        let mut absent_initial = payload.clone();
        absent_initial.initial_state = 1;
        absent_initial.refinement = Some(RefinementFailure::InitialNotAbstract { initial: 1 });
        let checked = fsl_replay_certificate_check::model_check::refinement_replay::replay_initial_refinement_query(
            &selected, 1, &absent_initial, &cancel,
        );
        assert!(
            matches!(checked, Err(fsl_replay::ReplayRefusal::ModelTrace(ref native))
            if matches!(native.as_ref(), fsl_replay::ModelTraceRefusal::InitialState { index: 1, count: 1 })),
            "{checked:?}"
        );
        let mut later = payload.clone();
        later.refinement = Some(RefinementFailure::NoAbstractMatch { position: 1 });
        let mut lasso = payload.clone();
        lasso.lasso = Some(fsl_replay::Lasso {
            entry: 0,
            terminal_stutter: true,
            terminal_stutter_delay: None,
        });
        let mut other_kind = payload.clone();
        other_kind.kind = CounterexampleKind::Deadlock;
        let mut delayed = payload.clone();
        delayed.final_delay = Some(
            filament_exact::Rational::new(
                filament_exact::Integer::from(1_i64),
                filament_exact::Integer::from(1_i64),
            )
            .unwrap(),
        );
        for evidence in [
            &mismatched_index,
            &absent_initial,
            &later,
            &lasso,
            &other_kind,
            &delayed,
        ] {
            let settled = settle(
                &selected,
                &cancel,
                Some(candidate(evidence)),
                output_owner(),
            );
            assert!(
                !matches!(
                    settled.safety().value.native_value(),
                    TerminalValue::Refuted
                ),
                "{evidence:?}"
            );
        }
    });
}

#[trace("FR-1051-AC-43", "FR-1051-AC-44", "FR-146-AC-8")]
#[test]
fn an_initial_query_uses_its_own_abstract_binding_and_original_cancellation() {
    let world = world();
    let payload = initial_failure(&world);
    with_request(&world, |request| {
        let mut selected = smt_request(request);
        selected.abstract_.initial = vec![world.abstract_initial_one()];
        let cancel = Cancel::new();
        let settled = settle(
            &selected,
            &cancel,
            Some(candidate(&payload)),
            output_owner(),
        );
        assert!(
            matches!(
                settled.safety().value.native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
            ),
            "{settled:?}"
        );
        let mut foreign = smt_request(request);
        foreign.concrete.initial = vec![world.abstract_initial()];
        let checked = fsl_replay_certificate_check::model_check::refinement_replay::replay_initial_refinement_query(
            &foreign, payload.initial_state, &payload, &cancel,
        );
        assert!(
            matches!(checked, Err(fsl_replay::ReplayRefusal::Admission(_))),
            "{checked:?}"
        );
        let selected = smt_request(request);
        cancel.cancel(filament_exact::CancelCause::Requested);
        let settled = settle(
            &selected,
            &cancel,
            Some(candidate(&payload)),
            output_owner(),
        );
        assert!(
            matches!(
                settled.safety().value.incomplete_cause(),
                Some(IncompleteCause::Cancelled {
                    source: filament_exact::CancelCause::Requested
                })
            ),
            "{settled:?}"
        );
    });
}

#[trace("FR-1051-AC-44", "FR-145-AC-6", "FR-146-AC-8")]
#[test]
fn an_initial_query_retains_its_native_scalar_ceiling() {
    let world = world();
    let payload = initial_failure(&world);
    with_request(&world, |request| {
        let mut selected = smt_request(request);
        selected.concrete_limits.meter.work_units = 0;
        let cancel = Cancel::new();
        let settled = settle(
            &selected,
            &cancel,
            Some(candidate(&payload)),
            output_owner(),
        );
        assert!(
            matches!(
                settled.safety().value.incomplete_cause(),
                Some(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::EvaluationMeter {
                        counter: filament_exact::LimitKind::WorkUnits
                    },
                    value: 0,
                    required: None,
                })
            ),
            "{settled:?}"
        );
    });
}
