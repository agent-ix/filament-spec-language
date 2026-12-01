// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-53 (task-product trace replay): a deadline-miss
//! trace forged for a schedulable task is refused by the replay.

use fsl_analyze::zone_check::{
    check_task_product, TaskProductSearchLimits, TaskProductSearchOutcome,
};
use fsl_eval::simulation::model::{
    TaskProductSystem, TaskProductTrace, TaskProductTraceStep, TaskTransitionAction, TimedSystem,
};
use ix_trace_rs::trace;

use super::world_with_task;
use crate::zone_support::exact;

/// R-53: one task released by `send`, period 4 ms.
///
/// Hand derivation: with work 1 ms and deadline 2 ms the job released at 0
/// runs alone (no other task), completes at 1 ms and meets its deadline, so
/// the claim `schedulable` is true. With work 2 ms and deadline 1 ms it
/// cannot finish by 1 ms and misses. The forged witness is the miss trace of
/// the second set (activate, dispatch, a miss step carrying demand 2 and
/// deadline 1), offered as a counterexample of the first: the replay takes
/// the first set's own identities and refuses the step, since its demand and
/// deadline are not the task's. Search of the first set finds no refutation.
#[trace("FR-1051-AC-16")]
#[test]
fn r53_a_miss_trace_forged_for_a_schedulable_task_is_refused_by_the_replay() {
    let missing = world_with_task(2, 1);
    let model = missing.system();
    let timed = TimedSystem::new(&model, "M").expect("dense timed model");
    let false_product = TaskProductSystem::new(timed, "TaskClaim").expect("checked task product");
    let initial = false_product.initial().into_iter().next().expect("initial");
    let activated = false_product
        .source_steps(&initial)
        .expect("task choices")
        .into_iter()
        .find(|step| !step.activations.is_empty())
        .expect("send activates the task");
    let dispatched = false_product
        .scheduler_steps(&activated.state)
        .into_iter()
        .find(|step| step.identity.action == TaskTransitionAction::Dispatch)
        .expect("the ready job dispatches");
    let at_deadline = false_product
        .delay(&dispatched.state, &exact(1, 1))
        .expect("source admits the deadline")
        .expect("the deadline instant is admissible");
    let miss = false_product
        .scheduler_steps(&at_deadline)
        .into_iter()
        .find(|step| step.identity.action == TaskTransitionAction::DeadlineMiss)
        .expect("the miss is an explicit step");
    let forged = TaskProductTrace {
        initial_state: 0,
        lasso_entry: None,
        steps: vec![
            TaskProductTraceStep {
                delay: exact(0, 1),
                transition: activated.transitions()[0].clone(),
            },
            TaskProductTraceStep {
                delay: exact(0, 1),
                transition: dispatched.transition(),
            },
            TaskProductTraceStep {
                delay: exact(1, 1),
                transition: miss.transition(),
            },
        ],
    };
    assert!(false_product
        .replay_trace(&forged)
        .expect("the miss replays on its own set")
        .deadline_missed());

    let schedulable = world_with_task(1, 2);
    let model = schedulable.system();
    let timed = TimedSystem::new(&model, "M").expect("dense timed model");
    let product = TaskProductSystem::new(timed, "TaskClaim").expect("checked task product");
    assert!(
        !matches!(
            check_task_product(&product, TaskProductSearchLimits { max_work: 4096 })
                .expect("the search is admitted"),
            TaskProductSearchOutcome::Refuted(_)
        ),
        "analysis finds no miss"
    );
    assert!(
        product.replay_trace(&forged).is_err(),
        "the forged miss is not reproduced"
    );
}
