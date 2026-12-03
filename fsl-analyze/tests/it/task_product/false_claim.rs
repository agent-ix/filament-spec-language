// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-53 (task-product trace replay): a deadline-miss
//! trace forged for a schedulable task is refused by the replay.

use fsl_analyze::zone_check::{
    check_task_product, TaskProductSearchLimits, TaskProductSearchOutcome,
};
use fsl_eval::simulation::model::{
    TaskProductReplayRefusal, TaskProductSystem, TaskProductTrace, TaskProductTraceStep,
    TaskProductTransition, TaskTransitionAction, TimedSystem,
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
    let initial = product
        .initial()
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .next()
        .expect("initial state");
    let activated = product
        .source_steps(&initial)
        .expect("task choices")
        .into_iter()
        .find(|step| !step.activations.is_empty())
        .expect("send activates the task");
    let dispatched = product
        .scheduler_steps(&activated.state)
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
            step(exact(0, 1), activated.transitions()[0].clone()),
            step(exact(0, 1), dispatched.transition()),
        ],
    };
    product
        .replay_trace(&genuine)
        .expect("the genuine prefix replays");
    let mut forged = genuine;
    forged.steps.push(step(
        exact(1, 1),
        TaskProductTransition::Task(Box::new(miss)),
    ));
    assert_eq!(
        product.replay_trace(&forged).err(),
        Some(TaskProductReplayRefusal::Member {
            step: Some(2),
            member: "/transition".to_owned(),
            supplied: "DeadlineMiss".to_owned(),
            recomputed: "no enabled step with this action".to_owned(),
        })
    );
}
