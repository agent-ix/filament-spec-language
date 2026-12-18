// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use ix_trace_rs::trace;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Evaluator {
    Interpreter,
    Jit,
}

fn plan(evaluator: Evaluator) -> ExecutionPlan<Evaluator> {
    ExecutionPlan::new(
        evaluator,
        Some(ExplorationMode::Standard),
    )
}

#[trace("FR-1054-AC-3")]
#[test]
fn pending_stop_descriptor_uses_the_single_accounting() {
    let pending = PendingStopDescriptor::new(
        3,
        "source-location",
        2_u64,
    );
    assert_eq!(pending.unwrap().next_slot.get(), 3);
}

#[trace("FR-1055-AC-2")]
#[test]
fn audit_sample_request_and_available_count_are_checked_explicitly() {
    assert_eq!(
        AuditSampleCount::from_option(None),
        Err(AuditSampleRefusal::Missing)
    );
    assert_eq!(
        AuditSampleCount::from_option(Some(0)),
        Err(AuditSampleRefusal::Zero)
    );
    let requested = AuditSampleCount::from_option(Some(2)).expect("positive count");
    assert_eq!(requested.check_fixed_n(2), Ok(()));
    assert_eq!(
        requested.check_merged_n(1),
        Err(AuditSampleRefusal::ExceedsAvailable {
            requested: 2,
            available: 1,
        })
    );
}

#[trace("FR-1054-AC-3")]
#[test]
fn strict_request_selects_primary_without_consulting_an_alternate() {
    let request = ExecutionPlanRequest::new(plan(Evaluator::Jit), None);
    let mut calls = Vec::new();

    let selected = select_execution_plan(request, |attempted| {
        calls.push(attempted);
        PlanPreflight::<_, &str, &str>::Ready("prepared")
    })
    .expect("the strict primary preflights");

    assert_eq!(calls, [plan(Evaluator::Jit)]);
    assert_eq!(selected.request, request);
    assert_eq!(selected.actual, plan(Evaluator::Jit));
    assert_eq!(selected.prepared, "prepared");
    assert_eq!(
        selected.attempts,
        [PlanAttempt {
            plan: plan(Evaluator::Jit),
            outcome: PlanAttemptOutcome::Selected,
        }]
    );
}

#[trace("FR-1054-AC-3")]
#[test]
fn eligible_refusal_selects_only_the_caller_alternate_and_keeps_metadata() {
    let request =
        ExecutionPlanRequest::new(plan(Evaluator::Jit), Some(plan(Evaluator::Interpreter)));
    let mut calls = Vec::new();

    let selected = select_execution_plan(request, |attempted| {
        calls.push(attempted);
        if attempted == plan(Evaluator::Jit) {
            PlanPreflight::<&str, _, &str>::EligibleRefusal("unsupported transitive entry")
        } else {
            PlanPreflight::<_, &str, &str>::Ready("alternate prepared")
        }
    })
    .expect("the caller's alternate preflights");

    assert_eq!(calls, [plan(Evaluator::Jit), plan(Evaluator::Interpreter)]);
    assert_eq!(selected.request, request);
    assert_eq!(selected.actual, plan(Evaluator::Interpreter));
    assert_eq!(selected.prepared, "alternate prepared");
    assert_eq!(
        selected.attempts,
        [
            PlanAttempt {
                plan: plan(Evaluator::Jit),
                outcome: PlanAttemptOutcome::EligibleRefusal("unsupported transitive entry"),
            },
            PlanAttempt {
                plan: plan(Evaluator::Interpreter),
                outcome: PlanAttemptOutcome::Selected,
            },
        ]
    );
}

#[trace("FR-1054-AC-3")]
#[test]
fn shared_model_selector_classifies_exploration_before_preparing_bindings() {
    let request = ExecutionPlanRequest::new(
        ExecutionPlan::new(
            Evaluator::Jit,
            Some(ExplorationMode::PackedGpu),
        ),
        Some(plan(Evaluator::Interpreter)),
    );
    let backends = fsl_eval::execution::SuppliedBackends::default();
    let limits = fsl_eval::execution::PrepareLimits::default();
    let call_limits = fsl_eval::execution::CallLimits {
        session: filament_eval::SessionLimits::default(),
    };
    let cancel = filament_exact::Cancel::new();
    let context = PlanExecutionContext {
        request,
        backends: &backends,
        prepare_limits: &limits,
        call_limits: &call_limits,
        cancel: &cancel,
    };

    let selected = select_model_evaluators(
        context,
        &[],
        NonZeroUsize::new(1).expect("nonzero worker count"),
        |evaluator| match evaluator {
            Evaluator::Interpreter => ExecutionBackendChoice::Interpreter,
            Evaluator::Jit => ExecutionBackendChoice::Jit,
        },
        |attempted| {
            if attempted.evaluator == Evaluator::Jit {
                PlanPreflight::EligibleRefusal(PlanSelectionRefusal::UnsupportedExploration(
                    ExplorationMode::PackedGpu,
                ))
            } else {
                PlanPreflight::Ready(())
            }
        },
        |_, _, bindings| {
            assert!(bindings.is_empty());
            Ok::<_, &'static str>(())
        },
    )
    .expect("the requested alternate satisfies route capability");

    assert_eq!(selected.actual, plan(Evaluator::Interpreter));
    assert_eq!(selected.prepared.results.len(), 1);
    assert_eq!(selected.attempts.len(), 2);
    assert!(matches!(
        selected.attempts[0].outcome,
        PlanAttemptOutcome::EligibleRefusal(WorkerPlanRefusal::Refused(
            PlanSelectionRefusal::UnsupportedExploration(ExplorationMode::PackedGpu)
        ))
    ));
}

#[trace("FR-1054-AC-3")]
#[test]
fn terminal_refusal_does_not_consult_the_alternate() {
    let request =
        ExecutionPlanRequest::new(plan(Evaluator::Jit), Some(plan(Evaluator::Interpreter)));
    let mut calls = Vec::new();

    let failure = select_execution_plan(request, |attempted| {
        calls.push(attempted);
        PlanPreflight::<(), _, ()>::TerminalRefusal("missing semantic finite bound")
    })
    .expect_err("semantic admission refusal is terminal");

    assert_eq!(calls, [plan(Evaluator::Jit)]);
    let PlanSelectionFailure::TerminalRefusal {
        request: actual_request,
        attempts,
    } = failure
    else {
        panic!("expected a terminal refusal");
    };
    assert_eq!(actual_request, request);
    assert_eq!(
        attempts,
        [PlanAttempt {
            plan: plan(Evaluator::Jit),
            outcome: PlanAttemptOutcome::TerminalRefusal("missing semantic finite bound"),
        }]
    );
}

#[trace("FR-1054-AC-3")]
#[test]
fn preparation_stop_does_not_consult_the_alternate() {
    let request =
        ExecutionPlanRequest::new(plan(Evaluator::Jit), Some(plan(Evaluator::Interpreter)));
    let mut calls = Vec::new();

    let failure = select_execution_plan(request, |attempted| {
        calls.push(attempted);
        PlanPreflight::<(), &str, _>::PreparationStopped("compile ceiling")
    })
    .expect_err("preparation stop is terminal");

    assert_eq!(calls, [plan(Evaluator::Jit)]);
    let PlanSelectionFailure::PreparationStopped {
        request: actual_request,
        attempts,
        plan: stopped_plan,
        stop,
    } = failure
    else {
        panic!("expected a preparation stop");
    };
    assert_eq!(actual_request, request);
    assert_eq!(stopped_plan, plan(Evaluator::Jit));
    assert_eq!(stop, "compile ceiling");
    assert_eq!(
        attempts,
        [PlanAttempt {
            plan: plan(Evaluator::Jit),
            outcome: PlanAttemptOutcome::PreparationStopped,
        }]
    );
}

#[trace("FR-1054-AC-3")]
#[test]
fn equal_primary_and_alternate_are_rejected_without_preflight() {
    let request = ExecutionPlanRequest::new(plan(Evaluator::Jit), Some(plan(Evaluator::Jit)));
    let mut called = false;

    let failure = select_execution_plan(request, |_| {
        called = true;
        PlanPreflight::<(), &str, &str>::Ready(())
    })
    .expect_err("duplicate plans are invalid");

    assert!(!called);
    assert!(matches!(
        failure,
        PlanSelectionFailure::InvalidAlternate { request: actual } if actual == request
    ));
}

#[trace("FR-1054-AC-3")]
#[test]
fn two_eligible_refusals_retain_both_ordered_attempts() {
    let request =
        ExecutionPlanRequest::new(plan(Evaluator::Jit), Some(plan(Evaluator::Interpreter)));

    let failure = select_execution_plan(request, |attempted| {
        PlanPreflight::<(), _, ()>::EligibleRefusal(match attempted.evaluator {
            Evaluator::Jit => "unsupported entry",
            Evaluator::Interpreter => "worker unavailable",
        })
    })
    .expect_err("both plans refuse preflight");

    let PlanSelectionFailure::Refused {
        request: actual_request,
        attempts,
    } = failure
    else {
        panic!("expected no viable plan");
    };
    assert_eq!(actual_request, request);
    assert_eq!(
        attempts,
        [
            PlanAttempt {
                plan: plan(Evaluator::Jit),
                outcome: PlanAttemptOutcome::EligibleRefusal("unsupported entry"),
            },
            PlanAttempt {
                plan: plan(Evaluator::Interpreter),
                outcome: PlanAttemptOutcome::EligibleRefusal("worker unavailable"),
            },
        ]
    );
}

struct LocalFactory {
    refuse_worker: Option<usize>,
}

impl WorkerPreparationFactory for LocalFactory {
    type Prepared = std::rc::Rc<usize>;
    type Refusal = &'static str;
    type Stop = &'static str;

    fn prepare_worker(
        &self,
        worker: usize,
    ) -> Result<Self::Prepared, WorkerPreparationError<Self::Refusal, Self::Stop>> {
        if self.refuse_worker == Some(worker) {
            Err(WorkerPreparationError::EligibleRefusal(
                "unavailable worker",
            ))
        } else {
            Ok(std::rc::Rc::new(worker))
        }
    }
}

#[trace("FR-1054-AC-2")]
#[test]
fn worker_preparation_keeps_non_send_values_local_until_all_are_ready() {
    let ran = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let ran_in_worker = std::sync::Arc::clone(&ran);
    let prepared = prepare_worker_cohort(
        LocalFactory {
            refuse_worker: None,
        },
        NonZeroUsize::new(3).expect("nonzero workers"),
        move |worker, prepared| {
            ran_in_worker.store(true, std::sync::atomic::Ordering::Release);
            Ok::<_, &'static str>((worker, *prepared))
        },
    )
    .expect("all workers prepare before selection");

    assert!(prepared.readiness.iter().all(|status| status.ready));
    assert!(!ran.load(std::sync::atomic::Ordering::Acquire));
    let cohort = prepared.run();
    assert!(cohort.readiness.iter().all(|status| status.ready));
    assert_eq!(
        cohort
            .results
            .iter()
            .map(|result| result.result.as_ref().expect("worker ran"))
            .cloned()
            .collect::<Vec<_>>(),
        [(0, 0), (1, 1), (2, 2)]
    );
}

#[trace("FR-1054-AC-2")]
#[test]
fn any_worker_preflight_failure_drops_ready_values_without_running() {
    let ran = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let ran_in_worker = std::sync::Arc::clone(&ran);
    let failure = prepare_and_run_workers(
        LocalFactory {
            refuse_worker: Some(1),
        },
        NonZeroUsize::new(3).expect("nonzero workers"),
        move |_, _prepared| {
            ran_in_worker.store(true, std::sync::atomic::Ordering::Release);
            Ok::<_, &'static str>(())
        },
    )
    .expect_err("one worker refused before the barrier");

    assert!(failure.permits_alternate());
    assert!(!ran.load(std::sync::atomic::Ordering::Acquire));
    assert_eq!(failure.failures.len(), 1);
    assert_eq!(failure.failures[0].worker, 1);
}
