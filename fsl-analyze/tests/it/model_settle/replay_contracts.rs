// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real deadlock, terminal, undefined and limited runs through settlement/replay.

use super::*;
use crate::route::TestRoot;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::{StateKey, TransitionSystem};

fn record(case: Case, output: &mut OutputAdmission) -> fsl_replay::ModelCheckRecord {
    let original = subject(&case.checked, &case.documents, case.initial.clone(), &["c"]);
    let certificate = fsl_replay::CertificateRequest {
        temporal_clock_selections: &[],
        subject: fsl_analyze::analyze::checked_model_subject(&original, &TestRoot::new().exec())
            .expect("the fixture proof bounds fit")
            .expect("the subject names its package"),
        item: fsl_replay::CheckItem::DeadlockFreedom,
        package_provision: fsl_package::provide_package(
            &case.checked,
            &[],
            fsl_package::EmitLimits::fixture(),
            &filament_exact::Cancel::new(),
        )
        .map(Some),
        smt_encoding: fsl_replay::SmtEncodingLimits::default(),
    };
    let replay = case.replay_data();
    settle_model_check(
        case.outcome,
        fsl_replay::ModelSettlementRequest {
            certificate: &certificate,
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Ok(replay),
        },
        output,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds")
}

#[trace("FR-124-AC-3", "FR-127-AC-1", "FR-128-AC-2")]
#[test]
fn terminal_predicates_do_not_turn_enabled_states_into_early_terminal_states() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    for (terminal, intended) in [
        ("", false),
        (
            "terminal Done using v on M when { self.value = 2 };\n",
            false,
        ),
        (
            "terminal Done using v on M when { self.value = 3 };\n",
            true,
        ),
        ("terminal Done using v on M any;\n", true),
    ] {
        let case = case(&with_terminal(terminal), &[2]);
        if intended {
            let settled = record(case, &mut output);
            assert!(matches!(
                settled.value().proof_view(),
                Some((
                    fsl_replay::ProofBasis::Exhaustive,
                    fsl_replay::Certification::Certified
                ))
            ));
            assert!(settled.counterexample().is_none());
        } else {
            let witness = counterexample(&case);
            assert_eq!(witness.kind, CounterexampleKind::Deadlock);
            assert_eq!(witness.prefix.len(), 1);
            let system = ModelSystem::new(case.subject().simulation, &mut TestRoot::new().exec())
                .expect("the model admits");
            let expansion = system
                .successors(
                    &system
                        .try_initial(&mut TestRoot::new().exec())
                        .expect("the fixture native initial domain constructs")[0],
                    &mut TestRoot::new().exec(),
                )
                .expect("the enabled state expands");
            let [(transition, state)] = expansion.successors.as_slice() else {
                panic!("one actual inc successor")
            };
            assert_eq!(crate::counter::value(state, "c"), 3);
            assert_eq!(&witness.prefix[0].transition, transition);
            assert_eq!(
                witness.prefix[0].post_state,
                StateKey::from_canonical_bytes(
                    system
                        .state_key(
                            state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &TestRoot::new().exec()
                        )
                        .expect("a key")
                        .0
                )
            );
            assert!(matches!(
                replay(&case, &witness, &filament_exact::Cancel::new())
                    .expect("the returned witness admits")
                    .settlement(),
                ModelTraceObservation::Reproduced {
                    value: ModelTraceValue::Truth(false),
                    ..
                }
            ));
            let settled = record(case, &mut output);
            assert!(matches!(
                settled.value().native_value(),
                TerminalValue::Refuted
            ));
            assert_eq!(settled.basis(), SettlementBasis::DecisiveCounterexample);
            assert_eq!(settled.truth(), Truth::Violated);
            assert_eq!(settled.counterexample().as_deref(), Some(&witness));
        }
    }
}

#[trace("FR-128-AC-3")]
#[test]
fn a_returned_counterexample_rejects_an_out_of_range_initial_state() {
    let case = case(CONTRACT, &[2]);
    let returned = counterexample(&case);
    let mut wrong_initial = returned.fixture_copy();
    wrong_initial.initial_state = 1;
    let error = replay(&case, wrong_initial, &filament_exact::Cancel::new())
        .expect_err("the initial index is outside the subject");
    assert_eq!(error.code(), Code::InvalidRuntimeInput);
    assert_eq!(error.cause(), Some("invalid-value"));
    let ReplayRefusal::ModelTrace(reason) = error else {
        panic!("typed trace refusal")
    };
    assert!(matches!(
        *reason,
        ModelTraceRefusal::InitialState { index: 1, count: 1 }
    ));
}

#[trace("FR-128-AC-3")]
#[test]
fn a_returned_counterexample_rejects_a_different_real_post_state_as_content_mismatch() {
    let case = case(CONTRACT, &[2]);
    let returned = counterexample(&case);
    let system = ModelSystem::new(case.subject().simulation, &mut TestRoot::new().exec())
        .expect("the model admits");
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs");
    let mut wrong_target = returned;
    wrong_target.prefix[0].post_state = StateKey::from_canonical_bytes(
        system
            .state_key(
                &initial[0],
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec(),
            )
            .expect("initial key")
            .0,
    );
    let error = replay(&case, wrong_target, &filament_exact::Cancel::new())
        .expect_err("inc cannot remain at value2");
    assert_eq!(error.code(), Code::StaleDependency);
    assert_eq!(error.cause(), Some("content-mismatch"));
    let ReplayRefusal::ModelTrace(reason) = error else {
        panic!("typed trace refusal")
    };
    assert!(matches!(
        *reason,
        ModelTraceRefusal::PostState { step: 0, .. }
    ));
}

#[trace("FR-127-AC-1", "FR-128-AC-6", "TC-721", "FR-255-AC-81")]
#[test]
fn returned_undefined_and_actual_state_limit_runs_settle_without_invented_outcomes() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let undefined = kernel_case(&with_terminal(TERMINAL_WHEN), DIVIDE, &[2]);
    let replay_subject = trace_subject(&undefined);
    let wire = request(
        &undefined.checked,
        &[],
        &undefined.documents.document,
        undefined.documents.snapshot_bytes(),
        &undefined.unit,
    );
    let (node, occurrence) = deadlock_freedom_clause();
    let settled = record(undefined, &mut output);
    assert!(matches!(
        settled.value().native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(settled.basis(), SettlementBasis::DecisiveCounterexample);
    let witness = settled
        .counterexample()
        .expect("refutation has its replayed counterexample");
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &witness.kind else {
        panic!("the reached terminal predicate divides by zero")
    };
    assert_eq!(evaluation.site.position, 1);
    assert_eq!(
        evaluation.cause,
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
    assert!(matches!(
        crate::model_intake_support::replay_model_trace(
            wire,
            &replay_subject,
            &envelope_at(witness, node, occurrence),
            None,
            ReplayLimits::default(),
            &filament_exact::Cancel::new()
        )
        .expect("the recorded mode is preserved")
        .settlement(),
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Undefined(_),
            trace_position: Some(1)
        }
    ));

    let plain = case(CONTRACT, &[0]);
    let mut item = plain.model_item();
    item.request.limits.limits.max_states = 1;
    let limits = item.request.limits;
    let outcome =
        check_model(item.request, &mut TestRoot::new().exec()).expect("the request admits");
    let settled = settle_model_check(
        outcome,
        fsl_replay::ModelSettlementRequest {
            certificate: &plain.request(),
            limits: &limits,
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Ok(plain.replay_data()),
        },
        &mut output,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    let TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) = settled.value().native_value() else {
        panic!("the reached state limit keeps the original typed stop");
    };
    assert_eq!(stop.setting, Some(ModelCheckLimit::MaxStates.setting()));
    assert_eq!(stop.bound, Some(1));
    assert!(stop.needed.is_none());
    let wire = serde_json::to_value(stop.wire::<(), _>(|_| ())).unwrap();
    assert!(wire["needed"].is_null());
    let decoded = fsl_replay_spine::spine::native_result::read_result_entry_stop(&wire)
        .unwrap_or_else(|error| {
            panic!("strict read at {}: {}", error.member.as_str(), error.source)
        });
    assert_eq!(decoded.setting, stop.setting);
    assert_eq!(decoded.bound, stop.bound);
    assert_eq!(decoded.needed, stop.needed);
    assert_eq!(settled.label(), ResultLabel::Failed);
    assert_eq!(settled.execution(), Execution::ResourceIncomplete);
    assert_eq!(settled.truth(), Truth::Unavailable);
    assert!(settled.counterexample().is_none());
}

/// `inc` may add one or two, so its one transition identity has two
/// successors from value 1: the recorded post-state key selects among them.
const CHOOSING_INC: &str = "pre CanInc using v on M::Counter::inc { self.value < 3 }\n\
     post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 or self.value - pre(self.value) = 2 }\n";

#[trace("FR-128-AC-1")]
#[test]
fn a_recorded_post_state_selects_among_the_successors_of_one_transition_identity() {
    let case = case(CHOOSING_INC, &[1]);
    let returned = counterexample(&case);
    let system = ModelSystem::new(case.subject().simulation, &mut TestRoot::new().exec())
        .expect("the model admits");
    let expansion = system
        .successors(
            &system
                .try_initial(&mut TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")[0],
            &mut TestRoot::new().exec(),
        )
        .expect("the enabled state expands");
    assert_eq!(
        expansion.successors.len(),
        2,
        "one identity, two successors"
    );
    assert_eq!(expansion.successors[0].0, expansion.successors[1].0);
    let taken = replay(
        &case,
        returned.fixture_copy(),
        &filament_exact::Cancel::new(),
    )
    .expect("the recorded successor replays");

    let other = expansion
        .successors
        .iter()
        .map(|(_, state)| {
            StateKey::from_canonical_bytes(
                system
                    .state_key(
                        state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &TestRoot::new().exec(),
                    )
                    .expect("a key")
                    .0,
            )
        })
        .find(|key| *key != returned.prefix[0].post_state)
        .expect("a second successor");
    let mut chosen = returned;
    chosen.prefix[0].post_state = other;
    let result = replay(&case, chosen, &filament_exact::Cancel::new())
        .expect("the other recorded successor is chosen");
    assert!(
        matches!(
            taken.settlement(),
            ModelTraceObservation::Reproduced {
                value: ModelTraceValue::Truth(false),
                ..
            }
        ),
        "{:?}",
        taken.settlement()
    );
    // Value 2 still enables `inc`, so the deadlock claim disagrees there: the
    // replay reached the other successor rather than refusing the key.
    assert!(
        matches!(result.settlement(), ModelTraceObservation::Inconclusive(_)),
        "{:?}",
        result.settlement()
    );
}
