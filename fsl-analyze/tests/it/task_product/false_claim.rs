// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-53 (task-product trace replay): a deadline-miss
//! trace forged for a schedulable task is refused by the replay.

use fsl_analyze::zone_check::{
    check_task_product, TaskProductSearchLimits, TaskProductSearchOutcome,
};
use fsl_eval::simulation::model::{
    TaskProductReplayRefusal, TaskProductSystem, TaskProductTrace, TaskProductTraceStep,
    TimedSystem,
};
use fsl_foundation::task_transition::{TaskProductTransition, TaskTransitionAction};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_boxed_rational, fixture_storage, FixtureCheckedCopy,
};
use ix_trace_rs::trace;

use super::world_with_task;
use crate::zone_support::exact;

/// R-53: one task released by `send`, period 4 ms, work 1 ms, deadline 2 ms.
///
/// Hand derivation: the job released at 0 runs alone (no other task), is
/// dispatched at 0 and completes at 1 ms, before its deadline at 2 ms, so
/// `schedulable` is true and no `DeadlineMiss` is ever enabled. The forged
/// witness is built from the product's own activation and dispatch, followed
/// by a `DeadlineMiss` identity for that job, after 1 ms (the instant the job
/// completes). The replay finds no enabled step with the action
/// `DeadlineMiss` at step 2 and refuses there. Search of the same product
/// finds no refutation.
#[trace("FR-1051-AC-16")]
#[test]
fn r53_a_miss_forged_for_a_schedulable_task_is_refused_at_the_miss_step() {
    let world = world_with_task(1, 2);
    let model = world.system();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let timed = TimedSystem::new(&model, "M", &exec).expect("dense timed model");
    let product = TaskProductSystem::new(timed, "TaskClaim", &exec).expect("checked task product");
    assert!(
        !matches!(
            check_task_product(
                &product,
                TaskProductSearchLimits { max_steps: 4096 },
                &mut exec,
            )
            .expect("the search is admitted"),
            TaskProductSearchOutcome::Refuted(_)
        ),
        "analysis finds no miss"
    );
    let initial = product
        .initial(&mut exec)
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .next()
        .expect("initial state");
    let activated = product
        .source_steps(&initial, &mut exec)
        .expect("task choices")
        .into_iter()
        .find(|step| !step.activations.is_empty())
        .expect("send activates the task");
    let dispatched = product
        .scheduler_steps(&activated.state, &exec)
        .expect("bounded scheduler steps")
        .into_iter()
        .find(|step| step.identity.action == TaskTransitionAction::Dispatch)
        .expect("the ready job dispatches");
    let mut miss = dispatched.identity.clone();
    miss.action = TaskTransitionAction::DeadlineMiss;
    let step = |delay, transition| TaskProductTraceStep { delay, transition };
    let genuine = TaskProductTrace {
        initial_state: 0,
        lasso_entry: None,
        steps: vec![
            step(
                fixture_boxed_rational(0, 1),
                activated.transitions()[0].clone(),
            ),
            step(fixture_boxed_rational(0, 1), dispatched.transition()),
        ],
    };
    product
        .replay_trace(&genuine, &mut exec)
        .expect("the genuine prefix replays");
    let states = product
        .replay_trace_states(&genuine, &mut exec)
        .expect("the genuine prefix states");
    let mut native = fsl_replay::TemporalCounterexample {
        initial_state: genuine.initial_state,
        prefix: genuine
            .steps
            .iter()
            .zip(states.iter().skip(1))
            .map(|(step, state)| fsl_replay::ModelStep {
                transition: step.transition.clone().into(),
                post_state: fsl_eval::simulation::StateKey::from_canonical_bytes(
                    product
                        .state_key(state, &exec)
                        .expect("a real task state key"),
                ),
                delay: Some((&*step.delay).fixture_copy()),
            })
            .collect(),
        over_binding: None,
        fairness: Vec::new(),
        kind: fsl_replay::CounterexampleKind::Formula,
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let (subject, claim) = super::replay_inputs(&world);
    let replay_root = crate::route::TestRoot::new();
    let mut replay_exec = replay_root.exec();
    let mut replay_resources = fsl_replay::TaskReplayResources {
        exec: &mut replay_exec,
        identity: world.system().identity_limits(),
        storage: fsl_replay::checker_storage(1_073_741_824),
    };
    let max_clocks = fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS;
    fsl_replay::replay_task_product_trace(
        &subject,
        &claim,
        max_clocks,
        &native,
        &mut replay_resources,
    )
    .expect("the public checker reconstructs and replays the honest prefix");
    assert!(
        matches!(
            fsl_replay::replay_task_product_counterexample(&subject, &claim, max_clocks, &native, &mut replay_resources),
            Ok(settlement) if matches!(settlement.observation(), fsl_replay::ModelTraceObservation::Inconclusive(
                fsl_replay::DisagreementCause::Verdicts { .. }
            ))
        ),
        "an executable finite prefix is not a schedulability refutation"
    );
    native.prefix.push(fsl_replay::ModelStep {
        transition: TaskProductTransition::Task(Box::new(miss.clone().into())),
        post_state: native
            .prefix
            .last()
            .expect("the dispatch step")
            .post_state
            .clone(),
        delay: Some(exact(1, 1)),
    });
    assert!(
        matches!(fsl_replay::replay_task_product_trace(&subject, &claim, max_clocks, &native, &mut replay_resources),
        Err(fsl_replay::outcome::TaskProductTraceReplayRefusal::InvalidRuntimeInput { pointer, supplied, recomputed })
            if pointer == "/prefix/2/transition" && supplied == "DeadlineMiss" && recomputed == "no enabled step with this action")
    );
    // Give the forgery a continuation so claim settlement reaches the
    // decisive miss's semantic rule, rather than its missing-lasso guard.
    let mut proposed_refutation = native
        .copy_within(fixture_bounds(), fixture_storage())
        .expect("bounded counterexample copy");
    proposed_refutation.lasso = Some(fsl_replay::Lasso {
        entry: proposed_refutation.prefix.len(),
        terminal_stutter: true,
        terminal_stutter_delay: Some(exact(1, 1)),
    });
    assert!(
        matches!(fsl_replay::replay_task_product_counterexample(&subject, &claim, max_clocks, &proposed_refutation, &mut replay_resources),
        Err(fsl_replay::outcome::TaskProductTraceReplayRefusal::InvalidRuntimeInput { pointer, supplied, recomputed })
            if pointer == "/prefix/2/transition" && supplied == "DeadlineMiss" && recomputed == "no enabled step with this action")
    );
    let mut forged = genuine;
    forged.steps.push(step(
        fixture_boxed_rational(1, 1),
        TaskProductTransition::Task(Box::new(miss)),
    ));
    assert!(matches!(product.replay_trace(&forged, &mut exec).err(),
        Some(TaskProductReplayRefusal::Member { step: Some(2), member, supplied, recomputed })
            if member == "/transition" && supplied == "DeadlineMiss" && recomputed == "no enabled step with this action"));
}
