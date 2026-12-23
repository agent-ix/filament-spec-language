// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original Initial-query replay and private post-binding aggregate folding.

use super::*;
use filament_exact::Cancel;
use fsl_replay_base::model_check::counterexample::{
    CounterexampleKind, RefinementFailure, TemporalCounterexample,
};

fn initial_failure() -> TemporalCounterexample {
    // Each fixture starts the concrete counter at one and the abstract at zero.
    TemporalCounterexample {
        initial_state: 0,
        prefix: Vec::new(),
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: None,
        blocked: Vec::new(),
        refinement: Some(RefinementFailure::InitialNotAbstract { initial: 0 }),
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

fn with_eval_context<R>(
    cancel: &Cancel,
    run: impl FnOnce(&mut fsl_eval::context::EvalContext<'_>) -> R,
) -> R {
    let fixture = fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel.clone());
    let mut context = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    run(&mut context)
}

fn settle(
    selected: &RefinementSmtRequest<'_>,
    cancel: &Cancel,
    evidence: Option<InitialRefinementReplay<'_>>,
    owner: OutputAdmission,
) -> StepRecordsSettlement {
    with_eval_context(cancel, |context| fold(selected, context, evidence, owner))
        .expect("the native Initial request has no physical construction failure")
}

fn fold(
    selected: &RefinementSmtRequest<'_>,
    context: &mut fsl_eval::context::EvalContext<'_>,
    evidence: Option<InitialRefinementReplay<'_>>,
    owner: OutputAdmission,
) -> Result<StepRecordsSettlement, StepSimulationRefusal> {
    let certification = certify_step_records(
        selected,
        None,
        &CertificateCheckLimits::default(),
        context,
        owner,
    )
    .expect("the original request supplies the Initial query selection");
    let parts = certification
        .entries
        .iter()
        .map(entry_part)
        .collect::<Vec<_>>();
    let mut effective = vec![EffectiveStepDecision::Holds; certification.entries.len()];
    effective[0] = EffectiveStepDecision::Counterexample;
    let verdicts = decisions(certification.entries, &parts, &effective);
    fold_selected_records(&verdicts, certification, &[], evidence, context)
}

fn test_safety(settled: &StepRecordsSettlement) -> &StepSimulationSettlement {
    let StepSafety::Settlement(safety) = &settled.safety else {
        panic!("an Initial candidate always owns its aggregate outcome")
    };
    safety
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
    let payload = initial_failure();
    with_request(&world, |request| {
        let selected = smt_request(request);
        let cancel = Cancel::new();
        let mut owner = output_owner();
        let checked = with_eval_context(&cancel, |context| {
            fsl_replay_certificate_check::model_check::refinement_replay::replay_initial_refinement_query(
                &selected, payload.initial_state, &payload, context, &mut owner,
            )
        });
        assert!(
            matches!(&checked, Ok(RefinementTraceSettlement::Reproduced { .. })),
            "{checked:?}"
        );
        let original_limit = owner.projected_node_limit();
        let settled = settle(&selected, &cancel, Some(candidate(&payload)), owner);
        assert!(
            matches!(
                test_safety(&settled).value.native_value(),
                TerminalValue::Refuted
            ),
            "{settled:?}"
        );
        assert_eq!(
            test_safety(&settled).basis,
            SettlementBasis::DecisiveCounterexample
        );
        assert_eq!(settled.output_owner.projected_node_limit(), original_limit);
    });
}

#[trace("FR-1051-AC-43", "FR-1051-AC-44", "FR-146-AC-8")]
#[test]
fn an_initial_query_rejects_other_records_parts_indices_and_trace_shapes() {
    let world = world();
    let payload = initial_failure();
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
                        test_safety(&settled).value.native_value(),
                        TerminalValue::Refuted
                    ));
                    continue;
                }
                _ => unreachable!(),
            }
            let settled = settle(&selected, &cancel, Some(evidence), output_owner());
            assert!(
                !matches!(
                    test_safety(&settled).value.native_value(),
                    TerminalValue::Refuted
                ),
                "case {wrong}"
            );
        }
        let mut mismatched_index = initial_failure();
        mismatched_index.refinement = Some(RefinementFailure::InitialNotAbstract { initial: 1 });
        let mut absent_initial = initial_failure();
        absent_initial.initial_state = 1;
        absent_initial.refinement = Some(RefinementFailure::InitialNotAbstract { initial: 1 });
        let mut owner = output_owner();
        let checked = with_eval_context(&cancel, |context| {
            fsl_replay_certificate_check::model_check::refinement_replay::replay_initial_refinement_query(
                &selected, 1, &absent_initial, context, &mut owner,
            )
        });
        assert!(
            matches!(checked, Err(ReplayRefusal::ModelTrace(ref native))
            if matches!(native.as_ref(), fsl_replay_certificate_check::model_check::replay::ModelTraceRefusal::InitialState { index: 1, count: 1 })),
            "{checked:?}"
        );
        let settled = settle(&selected, &cancel, Some(candidate(&absent_initial)), owner);
        assert!(!matches!(
            test_safety(&settled).value.native_value(),
            TerminalValue::Refuted
        ));
        let mut later = initial_failure();
        later.refinement = Some(RefinementFailure::NoAbstractMatch { position: 1 });
        let mut lasso = initial_failure();
        lasso.lasso = Some(fsl_replay_base::model_check::counterexample::Lasso {
            entry: 0,
            terminal_stutter: true,
            terminal_stutter_delay: None,
        });
        let mut other_kind = initial_failure();
        other_kind.kind = CounterexampleKind::Deadlock;
        let mut delayed = initial_failure();
        delayed.final_delay = Some(fsl_replay_base::test_support::fixture_rational(
            1_i64, 1_i64,
        ));
        for evidence in [&mismatched_index, &later, &lasso, &other_kind, &delayed] {
            let settled = settle(
                &selected,
                &cancel,
                Some(candidate(evidence)),
                output_owner(),
            );
            assert!(
                !matches!(
                    test_safety(&settled).value.native_value(),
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
    let payload = initial_failure();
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
                test_safety(&settled).value.native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
            ),
            "{settled:?}"
        );
        let mut foreign = smt_request(request);
        foreign.concrete.initial = vec![world.abstract_initial()];
        let mut owner = output_owner();
        let checked = with_eval_context(&cancel, |context| {
            fsl_replay_certificate_check::model_check::refinement_replay::replay_initial_refinement_query(
                &foreign, payload.initial_state, &payload, context, &mut owner,
            )
        });
        assert!(
            matches!(checked, Err(ReplayRefusal::Admission(_))),
            "{checked:?}"
        );
        let selected = smt_request(request);
        cancel.cancel(filament_exact::CancelCause::Requested);
        let settled = settle(&selected, &cancel, Some(candidate(&payload)), owner);
        assert!(
            matches!(
                test_safety(&settled).value.incomplete_cause(),
                Some(IncompleteCause::Stopped { stop })
                    if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
            ),
            "{settled:?}"
        );
    });
}

fn with_hypothesis(body: &str) -> World {
    World::with_mode(
        Variant {
            concrete_value: 1,
            ..Variant::CAS
        },
        &format!(
            "function remainder using v(x: Integer): Integer pure {{ 1 mod x }}\n{}\ninvariant Hypothesis using v on Impl::Counter at current {{ {body} }}\n",
            cas_refines_counter()
        ),
        filament_semantic_value::checking::CheckMode::Kernel,
    )
}

#[trace("FR-1051-AC-43", "FR-1051-AC-44", "FR-146-AC-8")]
#[test]
fn an_initial_candidate_requires_its_defined_true_concrete_hypotheses() {
    for (body, expected) in [
        ("self.value = 1", true),
        ("self.value = 0", false),
        ("remainder(0) = 0", false),
    ] {
        let world = with_hypothesis(body);
        let payload = initial_failure();
        with_request(&world, |request| {
            let selected = smt_request(request);
            let cancel = Cancel::new();
            let mut owner = output_owner();
            let original_limit = owner.projected_node_limit();
            let settled = settle(&selected, &cancel, Some(candidate(&payload)), owner);
            assert_eq!(
                matches!(
                    test_safety(&settled).value.native_value(),
                    TerminalValue::Refuted
                ),
                expected,
                "{body}: {settled:?}"
            );
            if !expected {
                assert!(
                    matches!(
                        test_safety(&settled).value.native_value(),
                        TerminalValue::Inconclusive(_)
                    ),
                    "{body}: {settled:?}"
                );
            }
            assert_eq!(settled.output_owner.projected_node_limit(), original_limit);
        });
    }
}

#[trace("FR-1051-AC-43", "FR-1051-AC-44", "FR-146-AC-8")]
#[test]
fn initial_hypothesis_replay_preserves_requested_cancellation() {
    let world = with_hypothesis("self.value = 1");
    let payload = initial_failure();
    with_request(&world, |request| {
        let selected = smt_request(request);
        let cancel = Cancel::new();
        let settled = settle(
            &selected,
            &cancel,
            Some(candidate(&payload)),
            output_owner(),
        );
        assert!(matches!(
            test_safety(&settled).value.native_value(),
            TerminalValue::Refuted
        ));
        let mut owner = output_owner();
        cancel.cancel(filament_exact::CancelCause::Requested);
        // Native replay reports the caller's cancellation before preparing the
        // hypotheses or building the enclosing settlement row.
        let native = with_eval_context(&cancel, |context| {
            fsl_replay_certificate_check::model_check::refinement_replay::replay_initial_refinement_query(
                &selected, payload.initial_state, &payload, context, &mut owner,
            )
        });
        assert!(
            matches!(
                &native,
                Err(ReplayRefusal::Stopped(record))
                    if record.cause == fsl_foundation::stop_record::StopCause::Cancelled
            ),
            "{native:?}"
        );
        assert_eq!(
            cancel.cause(),
            Some(filament_exact::CancelCause::Requested),
            "the live replay control retains the exact requested cause"
        );
    });
}
